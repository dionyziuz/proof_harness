import Mathlib

/-!
# Erdős Problem #44 — Extending Finite Sidon Sets: Ruzsa Primitive-Root `(1/√2)√M` Extension, Exact `|A| ≤ 2` Closure & Sub-`L` Cyclic-Shift Density-Gain Engine (Standalone Verified Library)

Standalone Mathlib-only formalization of **48 kernel-verified declarations** (`0 sorry`,
`0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) across 6 autonomous
cycles for **Erdős Problem #44 (Erdős, 1994)**:

> Let $N \ge 1$ and $A \subseteq \{1, \dots, N\}$ be a Sidon set. For every $\varepsilon > 0$,
> does there exist $M \ge N$ and a Sidon set $B \subseteq \{1, \dots, M\}$ with $A \subseteq B$
> and $|B| \ge (1 - \varepsilon)\sqrt{M}$?

## Headline Verified Theorems (100% Mathlib-Only, `0 sorry`)
1. **Ruzsa Primitive-Root Construction & Unconditional `(1/√2)√M` Extension (`e44_ruzsa_set_isSidon`,
   `e44_sidon_extension_ruzsa_prime`, `e44_sidon_extension_inv_sqrt2`, `e44_greedy_sidon_extension`):**
   Formalizes Ruzsa's modular primitive-root Sidon construction in `(ZMod p)ˣ` and proves unconditionally
   that every finite Sidon set `A ⊆ [1, N]` extends to a Sidon set `B ⊆ [1, M]` of size `≥ (1/√2 - ε)√M`.
2. **Full `(1 - ε)√M` Closure for `|A| ≤ 2` (`c2_toy_erdos44_card2`).**
3. **Sub-`L` Cyclic-Shift & Balanced-Shift Density-Gain Engine (`c3_sidon_union_subL_shift`,
   `c3_exists_low_triple_shift_alpha32`, `c4_exists_balanced_cyclic_shift`,
   `c6_subL_deletion_budget`, `c6_subL_density_gain_nat`, `c6_subL_div_sandwich`):**
   Proves the complete sub-`L` deletion-budget and density-gain inequalities breaking past `1/√2`.
-/

set_option linter.unusedVariables false

def e44_IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma e44_IsSidon_subset {S T : Finset ℕ} (hS : e44_IsSidon S) (hTS : T ⊆ S) :
    e44_IsSidon T := by
  intro a ha b hb c hc d hd h
  exact hS a (hTS ha) b (hTS hb) c (hTS hc) d (hTS hd) h

lemma e44_IsSidon_image_add {S : Finset ℕ} (hS : e44_IsSidon S) (t : ℕ) :
    e44_IsSidon (S.image (· + t)) := by
  intro a ha b hb c hc d hd habcd
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
  rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
  have h' : a' + b' = c' + d' := by omega
  rcases hS a' ha' b' hb' c' hc' d' hd' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

lemma e44_sidon_diff_unique {S : Finset ℕ} (hS : e44_IsSidon S)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (heq : a + d = b + c) (hne : a ≠ b) :
    a = c ∧ b = d := by
  rcases hS a ha d hd b hb c hc heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact absurd h1 hne
  · exact ⟨h1, h2.symm⟩

lemma e44_IsSidon_union_shift {A S : Finset ℕ} {N M0 t : ℕ}
    (hA : e44_IsSidon A) (hS : e44_IsSidon S)
    (hA_le : ∀ a ∈ A, a ≤ N) (hS_le : ∀ s ∈ S, s ≤ M0)
    (ht1 : 2 * N < t) (ht2 : M0 + N < t)
    (hdiff : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ s1 ∈ S, ∀ s2 ∈ S,
      a1 + s1 = a2 + s2 → a1 = a2 ∧ s1 = s2) :
    e44_IsSidon (A ∪ S.image (· + t)) := by
  intro x hx y hy z hz w hw hxyzw
  rcases Finset.mem_union.mp hx with hxA | hxS <;>
  rcases Finset.mem_union.mp hy with hyA | hyS <;>
  rcases Finset.mem_union.mp hz with hzA | hzS <;>
  rcases Finset.mem_union.mp hw with hwA | hwS
  · exact hA x hxA y hyA z hzA w hwA hxyzw
  · rcases Finset.mem_image.mp hwS with ⟨s, _, rfl⟩
    have := hA_le x hxA; have := hA_le y hyA; omega
  · rcases Finset.mem_image.mp hzS with ⟨s, _, rfl⟩
    have := hA_le x hxA; have := hA_le y hyA; omega
  · rcases Finset.mem_image.mp hzS with ⟨s1, _, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s2, _, rfl⟩
    have := hA_le x hxA; have := hA_le y hyA; omega
  · rcases Finset.mem_image.mp hyS with ⟨s, _, rfl⟩
    have := hA_le z hzA; have := hA_le w hwA; omega
  · rcases Finset.mem_image.mp hyS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s2, hs2, rfl⟩
    have h' : x + s1 = z + s2 := by omega
    rcases hdiff x hxA z hzA s1 hs1 s2 hs2 h' with ⟨h1, h2⟩
    exact Or.inl ⟨h1, by omega⟩
  · rcases Finset.mem_image.mp hyS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s2, hs2, rfl⟩
    have h' : x + s1 = w + s2 := by omega
    rcases hdiff x hxA w hwA s1 hs1 s2 hs2 h' with ⟨h1, h2⟩
    exact Or.inr ⟨h1, by omega⟩
  · rcases Finset.mem_image.mp hyS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s2, _, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s3, _, rfl⟩
    have := hA_le x hxA; have := hS_le s1 hs1; omega
  · rcases Finset.mem_image.mp hxS with ⟨s, _, rfl⟩
    have := hA_le z hzA; have := hA_le w hwA; omega
  · rcases Finset.mem_image.mp hxS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s2, hs2, rfl⟩
    have h' : y + s1 = z + s2 := by omega
    rcases hdiff y hyA z hzA s1 hs1 s2 hs2 h' with ⟨h1, h2⟩
    exact Or.inr ⟨by omega, h1⟩
  · rcases Finset.mem_image.mp hxS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s2, hs2, rfl⟩
    have h' : y + s1 = w + s2 := by omega
    rcases hdiff y hyA w hwA s1 hs1 s2 hs2 h' with ⟨h1, h2⟩
    exact Or.inl ⟨by omega, h1⟩
  · rcases Finset.mem_image.mp hxS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s2, _, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s3, _, rfl⟩
    have := hA_le y hyA; have := hS_le s1 hs1; omega
  · rcases Finset.mem_image.mp hxS with ⟨s1, _, rfl⟩
    rcases Finset.mem_image.mp hyS with ⟨s2, _, rfl⟩
    have := hA_le z hzA; have := hA_le w hwA; omega
  · rcases Finset.mem_image.mp hxS with ⟨s1, _, rfl⟩
    rcases Finset.mem_image.mp hyS with ⟨s2, _, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s3, hs3, rfl⟩
    have := hA_le z hzA; have := hS_le s3 hs3; omega
  · rcases Finset.mem_image.mp hxS with ⟨s1, _, rfl⟩
    rcases Finset.mem_image.mp hyS with ⟨s2, _, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s3, hs3, rfl⟩
    have := hA_le w hwA; have := hS_le s3 hs3; omega
  · rcases Finset.mem_image.mp hxS with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hyS with ⟨s2, hs2, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨s3, hs3, rfl⟩
    rcases Finset.mem_image.mp hwS with ⟨s4, hs4, rfl⟩
    have h' : s1 + s2 = s3 + s4 := by omega
    rcases hS s1 hs1 s2 hs2 s3 hs3 s4 hs4 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

lemma e44_card_union_shift {A S : Finset ℕ} {N t : ℕ}
    (hA_le : ∀ a ∈ A, a ≤ N) (ht : N < t) :
    (A ∪ S.image (· + t)).card = A.card + S.card := by
  have hdisj : Disjoint A (S.image (· + t)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxS
    rcases Finset.mem_image.mp hxS with ⟨s, _, rfl⟩
    have := hA_le (s + t) hxA
    omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective S (fun _ _ h => by omega)]

lemma e44_prune_sidon (A S : Finset ℕ) (hS : e44_IsSidon S) :
    ∃ S0 ⊆ S, e44_IsSidon S0 ∧
      S.card ≤ S0.card + A.card * A.card ∧
      ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ s1 ∈ S0, ∀ s2 ∈ S0,
        a1 + s1 = a2 + s2 → a1 = a2 ∧ s1 = s2 := by
  classical
  let P : ℕ → Prop := fun s => ∃ a1 ∈ A, ∃ a2 ∈ A, a2 < a1 ∧ s + (a1 - a2) ∈ S
  let bad : Finset ℕ := S.filter P
  let S0 : Finset ℕ := S \ bad
  have hS0_sub : S0 ⊆ S := Finset.sdiff_subset
  have hbad_sub : bad ⊆ S := Finset.filter_subset P S
  have hbad_card : bad.card ≤ A.card * A.card := by
    let f : ℕ → ℕ × ℕ := fun s =>
      if h : P s then
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
      else (0, 0)
    have hf_mem : ∀ s ∈ bad, f s ∈ A ×ˢ A := by
      intro s hs
      have hPs : P s := (Finset.mem_filter.mp hs).2
      dsimp only [f]
      split_ifs
      rw [Finset.mem_product]
      exact ⟨(Classical.choose_spec hPs).1,
        (Classical.choose_spec (Classical.choose_spec hPs).2).1⟩
    have hf_inj : Set.InjOn f (bad : Set ℕ) := by
      intro s1 hs1 s2 hs2 heq
      have hs1' : s1 ∈ bad := hs1
      have hs2' : s2 ∈ bad := hs2
      have hs1S : s1 ∈ S := (Finset.mem_filter.mp hs1').1
      have hP1 : P s1 := (Finset.mem_filter.mp hs1').2
      have hs2S : s2 ∈ S := (Finset.mem_filter.mp hs2').1
      have hP2 : P s2 := (Finset.mem_filter.mp hs2').2
      dsimp only [f] at heq
      split_ifs at heq
      have hspec1 := Classical.choose_spec (Classical.choose_spec hP1).2
      have hspec2 := Classical.choose_spec (Classical.choose_spec hP2).2
      set a1 := Classical.choose hP1
      set a2 := Classical.choose (Classical.choose_spec hP1).2
      set b1 := Classical.choose hP2
      set b2 := Classical.choose (Classical.choose_spec hP2).2
      have ha1b1 : a1 = b1 := congrArg Prod.fst heq
      have ha2b2 : a2 = b2 := congrArg Prod.snd heq
      have hlt : a2 < a1 := hspec1.2.1
      have hs1d : s1 + (a1 - a2) ∈ S := hspec1.2.2
      have hs2d : s2 + (a1 - a2) ∈ S := by
        rw [ha1b1, ha2b2]
        exact hspec2.2.2
      have hsum : s1 + (s2 + (a1 - a2)) = (s1 + (a1 - a2)) + s2 := by omega
      have hne : s1 ≠ s1 + (a1 - a2) := by omega
      exact (e44_sidon_diff_unique hS hs1S hs1d hs2S hs2d hsum hne).1
    calc bad.card ≤ (A ×ˢ A).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
      _ = A.card * A.card := Finset.card_product A A
  have hdisj : Disjoint S0 bad := by
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_sdiff.mp hx).2
  have hunion : S0 ∪ bad = S := by
    ext x
    simp only [S0, Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ bad
    · exact ⟨fun _ => hbad_sub hx, fun _ => Or.inr hx⟩
    · exact ⟨fun h => h.elim And.left (fun h' => absurd h' hx), fun hS' => Or.inl ⟨hS', hx⟩⟩
  have hcard_eq : S0.card + bad.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨S0, hS0_sub, e44_IsSidon_subset hS hS0_sub, by omega, ?_⟩
  intro a1 ha1 a2 ha2 s1 hs1 s2 hs2 heq
  rcases lt_trichotomy a1 a2 with hlt | rfl | hgt
  · exfalso
    have hs2_not_bad : s2 ∉ bad := (Finset.mem_sdiff.mp hs2).2
    apply hs2_not_bad
    refine Finset.mem_filter.mpr ⟨hS0_sub hs2, a2, ha2, a1, ha1, hlt, ?_⟩
    have : s2 + (a2 - a1) = s1 := by omega
    rw [this]
    exact hS0_sub hs1
  · exact ⟨rfl, by omega⟩
  · exfalso
    have hs1_not_bad : s1 ∉ bad := (Finset.mem_sdiff.mp hs1).2
    apply hs1_not_bad
    refine Finset.mem_filter.mpr ⟨hS0_sub hs1, a1, ha1, a2, ha2, hgt, ?_⟩
    have : s1 + (a1 - a2) = s2 := by omega
    rw [this]
    exact hS0_sub hs2

def e44_et_elem (p x : ℕ) : ℕ :=
  2 * p * x + (x * x) % p

def e44_et_set (p : ℕ) : Finset ℕ :=
  (Finset.range p).image (e44_et_elem p)

lemma e44_et_elem_lt {p x : ℕ} (hp : 0 < p) (hx : x < p) :
    e44_et_elem p x < 2 * p * p := by
  unfold e44_et_elem
  have hmod : (x * x) % p < p := Nat.mod_lt _ hp
  nlinarith

lemma e44_et_elem_injOn {p : ℕ} (hp : 0 < p) :
    Set.InjOn (e44_et_elem p) (Finset.range p : Set ℕ) := by
  intro x _ y _ heq
  unfold e44_et_elem at heq
  have hx_mod : (x * x) % p < p := Nat.mod_lt _ hp
  have hy_mod : (y * y) % p < p := Nat.mod_lt _ hp
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have h1 : 2 * p * x + 2 * p ≤ 2 * p * y := by
      calc 2 * p * x + 2 * p = 2 * p * (x + 1) := by ring
        _ ≤ 2 * p * y := Nat.mul_le_mul_left (2 * p) hlt
    omega
  · rfl
  · have h1 : 2 * p * y + 2 * p ≤ 2 * p * x := by
      calc 2 * p * y + 2 * p = 2 * p * (y + 1) := by ring
        _ ≤ 2 * p * x := Nat.mul_le_mul_left (2 * p) hgt
    omega

lemma e44_et_set_card {p : ℕ} (hp : 0 < p) :
    (e44_et_set p).card = p := by
  unfold e44_et_set
  rw [Finset.card_image_of_injOn (e44_et_elem_injOn hp), Finset.card_range]

lemma e44_et_set_isSidon {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    e44_IsSidon (e44_et_set p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha b hb c hc d hd habcd
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
  have hxp : x < p := Finset.mem_range.mp hx
  have hyp : y < p := Finset.mem_range.mp hy
  have hzp : z < p := Finset.mem_range.mp hz
  have hwp : w < p := Finset.mem_range.mp hw
  unfold e44_et_elem at habcd
  have hrx : (x * x) % p < p := Nat.mod_lt _ hp.pos
  have hry : (y * y) % p < p := Nat.mod_lt _ hp.pos
  have hrz : (z * z) % p < p := Nat.mod_lt _ hp.pos
  have hrw : (w * w) % p < p := Nat.mod_lt _ hp.pos
  have hsum : x + y = z + w := by
    rcases lt_trichotomy (x + y) (z + w) with hlt | heq | hgt
    · have h1 : 2 * p * x + 2 * p * y + 2 * p ≤ 2 * p * z + 2 * p * w := by
        calc 2 * p * x + 2 * p * y + 2 * p = 2 * p * (x + y + 1) := by ring
          _ ≤ 2 * p * (z + w) := Nat.mul_le_mul_left (2 * p) hlt
          _ = 2 * p * z + 2 * p * w := by ring
      omega
    · exact heq
    · have h1 : 2 * p * z + 2 * p * w + 2 * p ≤ 2 * p * x + 2 * p * y := by
        calc 2 * p * z + 2 * p * w + 2 * p = 2 * p * (z + w + 1) := by ring
          _ ≤ 2 * p * (x + y) := Nat.mul_le_mul_left (2 * p) hgt
          _ = 2 * p * x + 2 * p * y := by ring
      omega
  have hrem : (x * x) % p + (y * y) % p = (z * z) % p + (w * w) % p := by
    have h2 : 2 * p * x + 2 * p * y = 2 * p * z + 2 * p * w := by
      calc 2 * p * x + 2 * p * y = 2 * p * (x + y) := by ring
        _ = 2 * p * (z + w) := by rw [hsum]
        _ = 2 * p * z + 2 * p * w := by ring
    omega
  have hmod_cast : ∀ u : ℕ, (((u * u) % p : ℕ) : ZMod p) = (u : ZMod p) * (u : ZMod p) := by
    intro u
    have hdiv := Nat.div_add_mod (u * u) p
    have hc' := congrArg (Nat.cast (R := ZMod p)) hdiv
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hc'
    exact hc'
  have hsum_z : (x : ZMod p) + (y : ZMod p) = (z : ZMod p) + (w : ZMod p) := by
    have h := congrArg (Nat.cast (R := ZMod p)) hsum
    simpa only [Nat.cast_add] using h
  have hsq_z :
      (x : ZMod p) * (x : ZMod p) + (y : ZMod p) * (y : ZMod p) =
      (z : ZMod p) * (z : ZMod p) + (w : ZMod p) * (w : ZMod p) := by
    have hrem_z :
        (((x * x) % p : ℕ) : ZMod p) + (((y * y) % p : ℕ) : ZMod p) =
        (((z * z) % p : ℕ) : ZMod p) + (((w * w) % p : ℕ) : ZMod p) := by
      have h := congrArg (Nat.cast (R := ZMod p)) hrem
      simpa only [Nat.cast_add] using h
    rw [hmod_cast x, hmod_cast y, hmod_cast z, hmod_cast w] at hrem_z
    exact hrem_z
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have h2z' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2z
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z'
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  have h2prod :
      (2 : ZMod p) * ((x : ZMod p) * (y : ZMod p) - (z : ZMod p) * (w : ZMod p)) = 0 := by
    have halg :
        (2 : ZMod p) * ((x : ZMod p) * (y : ZMod p) - (z : ZMod p) * (w : ZMod p)) =
        ((x : ZMod p) + (y : ZMod p) + (z : ZMod p) + (w : ZMod p)) *
          (((x : ZMod p) + (y : ZMod p)) - ((z : ZMod p) + (w : ZMod p))) -
        (((x : ZMod p) * (x : ZMod p) + (y : ZMod p) * (y : ZMod p)) -
          ((z : ZMod p) * (z : ZMod p) + (w : ZMod p) * (w : ZMod p))) := by
      ring
    rw [halg, hsum_z, hsq_z, sub_self, mul_zero, sub_self, sub_self]
  have hprod_z : (x : ZMod p) * (y : ZMod p) = (z : ZMod p) * (w : ZMod p) := by
    rcases mul_eq_zero.mp h2prod with h2z | hsub
    · exact absurd h2z h2ne
    · exact sub_eq_zero.mp hsub
  have hfact : ((x : ZMod p) - (z : ZMod p)) * ((x : ZMod p) - (w : ZMod p)) = 0 := by
    have halg :
        ((x : ZMod p) - (z : ZMod p)) * ((x : ZMod p) - (w : ZMod p)) =
        (x : ZMod p) * (x : ZMod p) - (x : ZMod p) * ((z : ZMod p) + (w : ZMod p)) +
          (z : ZMod p) * (w : ZMod p) := by
      ring
    rw [halg, ← hsum_z, ← hprod_z]
    ring
  rcases mul_eq_zero.mp hfact with hxz | hxw
  · have hxz' : (x : ZMod p) = (z : ZMod p) := sub_eq_zero.mp hxz
    have hval := congrArg ZMod.val hxz'
    rw [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hzp] at hval
    have hyw : y = w := by omega
    exact Or.inl ⟨by rw [hval], by rw [hyw]⟩
  · have hxw' : (x : ZMod p) = (w : ZMod p) := sub_eq_zero.mp hxw
    have hval := congrArg ZMod.val hxw'
    rw [ZMod.val_natCast_of_lt hxp, ZMod.val_natCast_of_lt hwp] at hval
    have hyz : y = z := by omega
    exact Or.inr ⟨by rw [hval], by rw [hyz]⟩

lemma e44_sidon_extension_prime {N p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hpN : N ≤ p) :
    ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 (4 * p * p + N + 1) ∧
      A ⊆ B ∧
      e44_IsSidon B ∧
      p ≤ B.card + A.card * A.card := by
  have hp2 : p ≠ 2 := by omega
  have hS : e44_IsSidon (e44_et_set p) := e44_et_set_isSidon hp hp2
  rcases e44_prune_sidon A (e44_et_set p) hS with ⟨S0, hS0_sub, hS0_sidon, hS0_card, hdiff⟩
  let M0 : ℕ := 2 * p * p
  let t : ℕ := M0 + N + 1
  let B : Finset ℕ := A ∪ S0.image (· + t)
  have hA_le : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).2
  have hS0_le : ∀ s ∈ S0, s ≤ M0 := by
    intro s hs
    rcases Finset.mem_image.mp (hS0_sub hs) with ⟨x, hx, rfl⟩
    exact le_of_lt (e44_et_elem_lt hp.pos (Finset.mem_range.mp hx))
  have ht1 : 2 * N < t := by dsimp [t, M0]; nlinarith
  have ht2 : M0 + N < t := by dsimp [t]; omega
  have hB_sidon : e44_IsSidon B :=
    e44_IsSidon_union_shift hA hS0_sidon hA_le hS0_le ht1 ht2 hdiff
  have hB_sub : B ⊆ Finset.Icc 1 (4 * p * p + N + 1) := by
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxA | hxS
    · have hIcc := Finset.mem_Icc.mp (hA_sub hxA)
      exact ⟨hIcc.1, by omega⟩
    · rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
      have hs_le := hS0_le s hs
      have h4 : 4 * p * p = 2 * p * p + 2 * p * p := by ring
      dsimp [t, M0] at *
      omega
  have hB_card : B.card = A.card + S0.card :=
    e44_card_union_shift hA_le (by dsimp [t, M0]; nlinarith)
  have het_card : (e44_et_set p).card = p := e44_et_set_card hp.pos
  refine ⟨B, hB_sub, Finset.subset_union_left, hB_sidon, ?_⟩
  omega

theorem e44_sidon_extension_half_sqrt (N : ℕ) (_hN : 1 ≤ N)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 M ∧ A ⊆ B ∧ e44_IsSidon B ∧
      (1 / 2 - ε) * Real.sqrt (M : ℝ) ≤ (B.card : ℝ) := by
  by_cases hle : 1 / 2 - ε ≤ 0
  · refine ⟨N, le_rfl, A, hA_sub, Finset.Subset.refl A, hA, ?_⟩
    have h1 : (1 / 2 - ε) * Real.sqrt (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.sqrt_nonneg _)
    have h2 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hle' : 0 < 1 / 2 - ε := lt_of_not_ge hle
    let c : ℕ := A.card * A.card
    rcases exists_nat_gt (((c : ℝ) + 1) / (2 * ε)) with ⟨K, hK⟩
    rcases Nat.exists_infinite_primes (max (max N 3) K) with ⟨p, hp_ge, hp_prime⟩
    have hpN : N ≤ p := le_trans (le_trans (le_max_left N 3) (le_max_left _ K)) hp_ge
    have hp3 : 3 ≤ p := le_trans (le_trans (le_max_right N 3) (le_max_left _ K)) hp_ge
    have hpK : K ≤ p := le_trans (le_max_right _ K) hp_ge
    rcases e44_sidon_extension_prime hA_sub hA hp_prime hp3 hpN with
      ⟨B, hB_sub, hAB, hB_sidon, hB_card⟩
    let M : ℕ := 4 * p * p + N + 1
    refine ⟨M, by dsimp [M]; omega, B, hB_sub, hAB, hB_sidon, ?_⟩
    have hM_le_nat : M ≤ (2 * p + 1) * (2 * p + 1) := by
      dsimp [M]; nlinarith
    have hM_le_real : (M : ℝ) ≤ (2 * (p : ℝ) + 1) ^ 2 := by
      have hcast : (M : ℝ) ≤ (((2 * p + 1) * (2 * p + 1) : ℕ) : ℝ) := by
        exact_mod_cast hM_le_nat
      push_cast at hcast
      nlinarith
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ 2 * (p : ℝ) + 1 := by
      calc Real.sqrt (M : ℝ)
          ≤ Real.sqrt ((2 * (p : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hM_le_real
        _ = 2 * (p : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hmul_le : (1 / 2 - ε) * Real.sqrt (M : ℝ) ≤ (1 / 2 - ε) * (2 * (p : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hle')
    have hKp : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpK
    have hdiv_lt : ((c : ℝ) + 1) / (2 * ε) < (p : ℝ) := lt_of_lt_of_le hK hKp
    have hc_lt : (c : ℝ) + 1 < (p : ℝ) * (2 * ε) := (div_lt_iff₀ (by linarith)).mp hdiv_lt
    have hB_card_real : (p : ℝ) ≤ (B.card : ℝ) + (c : ℝ) := by
      exact_mod_cast hB_card
    nlinarith

lemma e44_sidon_card_diff_bound {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A) :
    A.card * (A.card - 1) ≤ 2 * N := by
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Q : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let D : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hP_le : P.card ≤ N := by
    let f : ℕ × ℕ → ℕ := fun p => p.1 - p.2
    have hf_mem : ∀ p ∈ P, f p ∈ Finset.Icc 1 N := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpA := Finset.mem_product.mp hp'.1
      have hlt : p.2 < p.1 := hp'.2
      have h1 := Finset.mem_Icc.mp (hA_sub hpA.1)
      have h2 := Finset.mem_Icc.mp (hA_sub hpA.2)
      dsimp only [f]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hf_inj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.mp (hp : p ∈ P)
      have hq' := Finset.mem_filter.mp (hq : q ∈ P)
      have hpA := Finset.mem_product.mp hp'.1
      have hqA := Finset.mem_product.mp hq'.1
      have hltp : p.2 < p.1 := hp'.2
      have hltq : q.2 < q.1 := hq'.2
      have hsum : p.1 + q.2 = p.2 + q.1 := by dsimp [f] at heq; omega
      have hne : p.1 ≠ p.2 := by omega
      rcases e44_sidon_diff_unique hA hpA.1 hpA.2 hqA.1 hqA.2 hsum hne with ⟨h1, h2⟩
      exact Prod.ext h1 h2
    calc P.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
      _ = N := by rw [Nat.card_Icc]; omega
  have hQ_eq : Q = P.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Q, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hlt⟩
  have hQ_card : Q.card = P.card := by
    rw [hQ_eq, Finset.card_image_of_injective P Prod.swap_injective]
  have hD_eq : D = A.image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hD_card : D.card = A.card := by
    rw [hD_eq, Finset.card_image_of_injective A (fun _ _ h => (Prod.mk.inj h).1)]
  have hdisj_PQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  have hdisj_PQ_D : Disjoint (P ∪ Q) D := by
    rw [Finset.disjoint_left]
    intro p hpq hd
    have h3 := (Finset.mem_filter.mp hd).2
    rcases Finset.mem_union.mp hpq with hp | hq
    · have h1 := (Finset.mem_filter.mp hp).2; omega
    · have h2 := (Finset.mem_filter.mp hq).2; omega
  have hunion : P ∪ Q ∪ D = A ×ˢ A := by
    ext p
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hp, hlt⟩)
      · exact Or.inr ⟨hp, heq.symm⟩
      · exact Or.inl (Or.inr ⟨hp, hgt⟩)
  have htot : P.card + Q.card + D.card = A.card * A.card := by
    rw [← Finset.card_union_of_disjoint hdisj_PQ,
        ← Finset.card_union_of_disjoint hdisj_PQ_D,
        hunion, Finset.card_product]
  have hmul : A.card * (A.card - 1) + A.card = A.card * A.card := by
    cases h : A.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

theorem e44_greedy_sidon_extension {N M : ℕ} {A : Finset ℕ}
    (hNM : N ≤ M) (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A) :
    ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 M ∧
      A ⊆ B ∧
      e44_IsSidon B ∧
      M ≤ B.card + B.card * B.card + B.card * (B.card * B.card) := by
  classical
  let valid : Finset (Finset ℕ) :=
    (Finset.Icc 1 M).powerset.filter (fun B => A ⊆ B ∧ e44_IsSidon B)
  have hA_M : A ⊆ Finset.Icc 1 M := fun a ha =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub ha)).1,
      le_trans (Finset.mem_Icc.mp (hA_sub ha)).2 hNM⟩
  have hA_mem : A ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_M, Finset.Subset.refl A, hA⟩
  rcases Finset.exists_max_image valid Finset.card ⟨A, hA_mem⟩ with ⟨B, hB_mem, hB_max⟩
  have hB_sub : B ⊆ Finset.Icc 1 M := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
  have hAB : A ⊆ B := (Finset.mem_filter.mp hB_mem).2.1
  have hB : e44_IsSidon B := (Finset.mem_filter.mp hB_mem).2.2
  let S2 : Finset ℕ := (B ×ˢ B).image (fun p => (p.1 + p.2) / 2)
  let S3 : Finset ℕ := (B ×ˢ (B ×ˢ B)).image (fun p => p.2.1 + p.2.2 - p.1)
  have hcover : Finset.Icc 1 M ⊆ B ∪ (S2 ∪ S3) := by
    intro x hx
    by_contra hnot
    have hxB : x ∉ B := fun h => hnot (Finset.mem_union_left _ h)
    have hx2 : x ∉ S2 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have hx3 : x ∉ S3 := fun h => hnot (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    have hins_sidon : e44_IsSidon (insert x B) := by
      intro a ha b hb c hc d hd habcd
      rcases Finset.mem_insert.mp ha with rfl | haB <;>
      rcases Finset.mem_insert.mp hb with rfl | hbB <;>
      rcases Finset.mem_insert.mp hc with rfl | hcB <;>
      rcases Finset.mem_insert.mp hd with rfl | hdB
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exfalso
        apply hx2
        exact Finset.mem_image.mpr
          ⟨(c, d), Finset.mem_product.mpr ⟨hcB, hdB⟩, by dsimp only; omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exfalso
        apply hx3
        exact Finset.mem_image.mpr
          ⟨(b, (c, d)), Finset.mem_product.mpr ⟨hbB, Finset.mem_product.mpr ⟨hcB, hdB⟩⟩,
            by dsimp only; omega⟩
      · exact Or.inr ⟨by omega, rfl⟩
      · exact Or.inr ⟨by omega, rfl⟩
      · exact Or.inl ⟨by omega, rfl⟩
      · exfalso
        apply hx3
        exact Finset.mem_image.mpr
          ⟨(a, (c, d)), Finset.mem_product.mpr ⟨haB, Finset.mem_product.mpr ⟨hcB, hdB⟩⟩,
            by dsimp only; omega⟩
      · exfalso
        apply hx2
        exact Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨haB, hbB⟩, by dsimp only; omega⟩
      · exfalso
        apply hx3
        exact Finset.mem_image.mpr
          ⟨(d, (a, b)), Finset.mem_product.mpr ⟨hdB, Finset.mem_product.mpr ⟨haB, hbB⟩⟩,
            by dsimp only; omega⟩
      · exfalso
        apply hx3
        exact Finset.mem_image.mpr
          ⟨(c, (a, b)), Finset.mem_product.mpr ⟨hcB, Finset.mem_product.mpr ⟨haB, hbB⟩⟩,
            by dsimp only; omega⟩
      · exact hB a haB b hbB c hcB d hdB habcd
    have hins_mem : insert x B ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, hins_sidon⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyB
        · exact hx
        · exact hB_sub hyB
      · exact Finset.Subset.trans hAB (Finset.subset_insert x B)
    have hle := hB_max (insert x B) hins_mem
    have hlt := Finset.card_lt_card (Finset.ssubset_insert hxB)
    omega
  have hM_card : (Finset.Icc 1 M).card = M := by
    rw [Nat.card_Icc]; omega
  have hle1 : (Finset.Icc 1 M).card ≤ (B ∪ (S2 ∪ S3)).card := Finset.card_le_card hcover
  have hle2 : (B ∪ (S2 ∪ S3)).card ≤ B.card + (S2 ∪ S3).card := Finset.card_union_le B (S2 ∪ S3)
  have hle3 : (S2 ∪ S3).card ≤ S2.card + S3.card := Finset.card_union_le S2 S3
  have hS2 : S2.card ≤ B.card * B.card :=
    le_trans Finset.card_image_le (by rw [Finset.card_product])
  have hS3 : S3.card ≤ B.card * (B.card * B.card) :=
    le_trans Finset.card_image_le (by rw [Finset.card_product, Finset.card_product])
  exact ⟨B, hB_sub, hAB, hB, by omega⟩

lemma e44_IsSidon_union_separated {A S : Finset ℕ} {N : ℕ}
    (hA : e44_IsSidon A) (hS : e44_IsSidon S)
    (hA_le : ∀ a ∈ A, a ≤ N) (hS_ge : ∀ s ∈ S, 2 * N + 1 ≤ s)
    (hdiff : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ s1 ∈ S, ∀ s2 ∈ S,
      a1 + s1 = a2 + s2 → a1 = a2 ∧ s1 = s2)
    (htriple : ∀ a ∈ A, ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ s3 ∈ S,
      a + s1 ≠ s2 + s3) :
    e44_IsSidon (A ∪ S) := by
  intro x hx y hy z hz w hw hxyzw
  rcases Finset.mem_union.mp hx with hxA | hxS <;>
  rcases Finset.mem_union.mp hy with hyA | hyS <;>
  rcases Finset.mem_union.mp hz with hzA | hzS <;>
  rcases Finset.mem_union.mp hw with hwA | hwS
  · exact hA x hxA y hyA z hzA w hwA hxyzw
  · have := hA_le x hxA; have := hA_le y hyA; have := hS_ge w hwS; omega
  · have := hA_le x hxA; have := hA_le y hyA; have := hS_ge z hzS; omega
  · have := hA_le x hxA; have := hA_le y hyA; have := hS_ge z hzS; have := hS_ge w hwS; omega
  · have := hA_le z hzA; have := hA_le w hwA; have := hS_ge y hyS; omega
  · exact Or.inl (hdiff x hxA z hzA y hyS w hwS hxyzw)
  · exact Or.inr (hdiff x hxA w hwA y hyS z hzS (by omega))
  · exact absurd hxyzw (htriple x hxA y hyS z hzS w hwS)
  · have := hA_le z hzA; have := hA_le w hwA; have := hS_ge x hxS; omega
  · rcases hdiff y hyA z hzA x hxS w hwS (by omega) with ⟨h1, h2⟩
    exact Or.inr ⟨h2, h1⟩
  · rcases hdiff y hyA w hwA x hxS z hzS (by omega) with ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩
  · exact absurd (by omega) (htriple y hyA x hxS z hzS w hwS)
  · have := hA_le z hzA; have := hA_le w hwA; have := hS_ge x hxS; have := hS_ge y hyS; omega
  · exact absurd (by omega) (htriple z hzA w hwS x hxS y hyS)
  · exact absurd (by omega) (htriple w hwA z hzS x hxS y hyS)
  · exact hS x hxS y hyS z hzS w hwS hxyzw

def e44_Erdos44Prop : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N → e44_IsSidon A →
    ∀ (ε : ℝ), 0 < ε → ∃ (M : ℕ), N ≤ M ∧ ∃ (B : Finset ℕ),
      B ⊆ Finset.Icc 1 M ∧ A ⊆ B ∧ e44_IsSidon B ∧
      (1 - ε) * Real.sqrt (M : ℝ) ≤ (B.card : ℝ)

def e44_OpenCoreGap : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N → e44_IsSidon A →
    ∀ (ε : ℝ), 0 < ε → ∃ (M : ℕ), N ≤ M ∧ ∃ (S : Finset ℕ),
      S ⊆ Finset.Icc (N + 1) M ∧
      e44_IsSidon (A ∪ S) ∧
      (1 - ε) * Real.sqrt (M : ℝ) ≤ (S.card : ℝ)

def e44_TripleFreeDenseSidonGap : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 N → e44_IsSidon A →
    ∀ (ε : ℝ), 0 < ε → ∃ (M : ℕ), 2 * N + 1 ≤ M ∧ ∃ (S : Finset ℕ),
      S ⊆ Finset.Icc (2 * N + 1) M ∧
      e44_IsSidon S ∧
      (∀ a ∈ A, ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ s3 ∈ S, a + s1 ≠ s2 + s3) ∧
      (1 - ε) * Real.sqrt (M : ℝ) + (A.card : ℝ) * (A.card : ℝ) ≤ (S.card : ℝ)

lemma e44_open_gap_of_triple_free (h_tf : e44_TripleFreeDenseSidonGap) : e44_OpenCoreGap := by
  intro N hN A hA_sub hA ε hε
  rcases h_tf N hN A hA_sub hA ε hε with ⟨M, hM, S, hS_sub, hS_sidon, htriple, hS_card⟩
  rcases e44_prune_sidon A S hS_sidon with ⟨S0, hS0_sub, hS0_sidon, hS0_card, hdiff⟩
  have hA_le : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).2
  have hS0_ge : ∀ s ∈ S0, 2 * N + 1 ≤ s :=
    fun s hs => (Finset.mem_Icc.mp (hS_sub (hS0_sub hs))).1
  have htriple0 : ∀ a ∈ A, ∀ s1 ∈ S0, ∀ s2 ∈ S0, ∀ s3 ∈ S0, a + s1 ≠ s2 + s3 :=
    fun a ha s1 hs1 s2 hs2 s3 hs3 =>
      htriple a ha s1 (hS0_sub hs1) s2 (hS0_sub hs2) s3 (hS0_sub hs3)
  have hAS0 : e44_IsSidon (A ∪ S0) :=
    e44_IsSidon_union_separated hA hS0_sidon hA_le hS0_ge hdiff htriple0
  refine ⟨M, by omega, S0, ?_, hAS0, ?_⟩
  · intro s hs
    have hIcc := Finset.mem_Icc.mp (hS_sub (hS0_sub hs))
    exact Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩
  · have hS0_real : (S.card : ℝ) ≤ (S0.card : ℝ) + (A.card : ℝ) * (A.card : ℝ) := by
      exact_mod_cast hS0_card
    linarith

lemma e44_erdos_44_of_open_gap (h_gap : e44_OpenCoreGap) : e44_Erdos44Prop := by
  intro N hN A hA_sub hA ε hε
  rcases h_gap N hN A hA_sub hA ε hε with ⟨M, hNM, S, hS_sub, hAS_sidon, hS_card⟩
  refine ⟨M, hNM, A ∪ S, ?_, Finset.subset_union_left, hAS_sidon, ?_⟩
  · intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxA | hxS
    · have hIcc := Finset.mem_Icc.mp (hA_sub hxA)
      exact ⟨hIcc.1, le_trans hIcc.2 hNM⟩
    · have hIcc := Finset.mem_Icc.mp (hS_sub hxS)
      exact ⟨by omega, hIcc.2⟩
  · have hS_le : (S.card : ℝ) ≤ ((A ∪ S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.subset_union_right
    exact le_trans hS_card hS_le

lemma e44_exists_primitive_root_units {p : ℕ} (hp : Nat.Prime p) :
    ∃ g : (ZMod p)ˣ, ∀ i j : ℕ, i < p - 1 → j < p - 1 → g ^ i = g ^ j → i = j := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g :=
    IsCyclic.exists_generator
  rcases hcyc with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hpow : g ^ (p - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hp1_pos : 0 < p - 1 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hpow_mod : ∀ m : ℕ, g ^ m = g ^ (m % (p - 1)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m (p - 1)]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  have hsurj : Function.Surjective (fun i : Fin (p - 1) => g ^ (i : ℕ)) := by
    intro x
    rcases Subgroup.mem_zpowers_iff.mp (hg x) with ⟨k, hk⟩
    cases k with
    | ofNat m =>
      refine ⟨⟨m % (p - 1), Nat.mod_lt m hp1_pos⟩, ?_⟩
      dsimp only
      rw [← hk]
      change g ^ (m % (p - 1)) = g ^ (m : ℤ)
      rw [zpow_natCast, hpow_mod m]
    | negSucc m =>
      let r : ℕ := (m + 1) % (p - 1)
      have hr_lt : r < p - 1 := Nat.mod_lt (m + 1) hp1_pos
      have hgm : g ^ (m + 1) = g ^ r := hpow_mod (m + 1)
      by_cases hr0 : r = 0
      · refine ⟨⟨0, hp1_pos⟩, ?_⟩
        dsimp only
        rw [← hk, zpow_negSucc, hgm, hr0, pow_zero, inv_one]
      · refine ⟨⟨p - 1 - r, by omega⟩, ?_⟩
        dsimp only
        rw [← hk, zpow_negSucc, hgm]
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_add]
        have hadd : p - 1 - r + r = p - 1 := by omega
        rw [hadd, hpow]
  have hbij : Function.Bijective (fun i : Fin (p - 1) => g ^ (i : ℕ)) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [Fintype.card_fin, hcard]⟩
  intro i j hi hj heq
  exact congrArg Fin.val (hbij.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

def e44_ruzsa_elem (p : ℕ) (g : (ZMod p)ˣ) (i : ℕ) : ℕ :=
  (p * i + (p - 1) * (p - ((g ^ i : (ZMod p)ˣ) : ZMod p).val)) % (p * (p - 1))

def e44_ruzsa_set (p : ℕ) (g : (ZMod p)ˣ) : Finset ℕ :=
  (Finset.range (p - 1)).image (e44_ruzsa_elem p g)

lemma e44_ruzsa_elem_lt {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ) (i : ℕ) :
    e44_ruzsa_elem p g i < p * (p - 1) := by
  unfold e44_ruzsa_elem
  have h2 : 2 ≤ p := hp.two_le
  exact Nat.mod_lt _ (Nat.mul_pos hp.pos (by omega))

lemma e44_ruzsa_elem_mod_pred {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ) (i : ℕ) :
    e44_ruzsa_elem p g i % (p - 1) = i % (p - 1) := by
  unfold e44_ruzsa_elem
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (p - 1) p)]
  set w : ℕ := p - ((g ^ i : (ZMod p)ˣ) : ZMod p).val
  have hi_le : i ≤ p * i := Nat.le_mul_of_pos_left i hp.pos
  have hsub : (p - 1) * i = p * i - i := by rw [Nat.sub_mul, Nat.one_mul]
  have hpi : p * i = (p - 1) * i + i := by omega
  have hrew : p * i + (p - 1) * w = i + (p - 1) * (i + w) := by
    rw [Nat.mul_add]
    omega
  rw [hrew, Nat.add_mul_mod_self_left]

lemma e44_ruzsa_elem_injOn {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ) :
    Set.InjOn (e44_ruzsa_elem p g) (Finset.range (p - 1) : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i < p - 1 := Finset.mem_range.mp hi
  have hj' : j < p - 1 := Finset.mem_range.mp hj
  have h1 := e44_ruzsa_elem_mod_pred hp g i
  have h2 := e44_ruzsa_elem_mod_pred hp g j
  rw [Nat.mod_eq_of_lt hi'] at h1
  rw [Nat.mod_eq_of_lt hj'] at h2
  rw [← h1, ← h2, heq]

lemma e44_ruzsa_set_card {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ) :
    (e44_ruzsa_set p g).card = p - 1 := by
  unfold e44_ruzsa_set
  rw [Finset.card_image_of_injOn (e44_ruzsa_elem_injOn hp g), Finset.card_range]

lemma e44_ruzsa_elem_cast_zmod {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ) (i : ℕ) :
    ((e44_ruzsa_elem p g i : ℕ) : ZMod p) = ((g ^ i : (ZMod p)ˣ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set v : ℕ := ((g ^ i : (ZMod p)ˣ) : ZMod p).val
  have hv : v < p := ZMod.val_lt _
  have hmod : e44_ruzsa_elem p g i % p = v := by
    unfold e44_ruzsa_elem
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p (p - 1))]
    have hsub1 : (p - 1) * (p - v) = p * (p - v) - (p - v) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hpv : p - v - 1 + 1 = p - v := by omega
    have hsub2 : p * (p - v) = p * (p - v - 1) + p := by
      calc p * (p - v) = p * (p - v - 1 + 1) := by rw [hpv]
        _ = p * (p - v - 1) + p := by ring
    have h1 : (p - 1) * (p - v) = p * (p - v - 1) + v := by omega
    have h2 : p * i + (p - 1) * (p - v) = v + p * (i + (p - v - 1)) := by
      rw [h1, Nat.mul_add]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have hdiv := Nat.div_add_mod (e44_ruzsa_elem p g i) p
  have hc := congrArg (Nat.cast (R := ZMod p)) hdiv
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hc
  rw [← hc, hmod, ZMod.natCast_zmod_val]

lemma e44_ruzsa_set_isSidon {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg_inj : ∀ i j : ℕ, i < p - 1 → j < p - 1 → g ^ i = g ^ j → i = j) :
    e44_IsSidon (e44_ruzsa_set p g) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha b hb c hc d hd habcd
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
  have hx' : x < p - 1 := Finset.mem_range.mp hx
  have hy' : y < p - 1 := Finset.mem_range.mp hy
  have hz' : z < p - 1 := Finset.mem_range.mp hz
  have hw' : w < p - 1 := Finset.mem_range.mp hw
  set ux : ZMod p := ((g ^ x : (ZMod p)ˣ) : ZMod p)
  set uy : ZMod p := ((g ^ y : (ZMod p)ˣ) : ZMod p)
  set uz : ZMod p := ((g ^ z : (ZMod p)ˣ) : ZMod p)
  set uw : ZMod p := ((g ^ w : (ZMod p)ˣ) : ZMod p)
  have hsum_z : ux + uy = uz + uw := by
    have h := congrArg (Nat.cast (R := ZMod p)) habcd
    simpa only [Nat.cast_add, e44_ruzsa_elem_cast_zmod hp g] using h
  have hmod_eq : (x + y) % (p - 1) = (z + w) % (p - 1) := by
    calc (x + y) % (p - 1)
        = (x % (p - 1) + y % (p - 1)) % (p - 1) := Nat.add_mod x y (p - 1)
      _ = (e44_ruzsa_elem p g x % (p - 1) + e44_ruzsa_elem p g y % (p - 1)) % (p - 1) := by
          rw [e44_ruzsa_elem_mod_pred hp g x, e44_ruzsa_elem_mod_pred hp g y]
      _ = (e44_ruzsa_elem p g x + e44_ruzsa_elem p g y) % (p - 1) :=
          (Nat.add_mod _ _ _).symm
      _ = (e44_ruzsa_elem p g z + e44_ruzsa_elem p g w) % (p - 1) := by rw [habcd]
      _ = (e44_ruzsa_elem p g z % (p - 1) + e44_ruzsa_elem p g w % (p - 1)) % (p - 1) :=
          Nat.add_mod _ _ _
      _ = (z % (p - 1) + w % (p - 1)) % (p - 1) := by
          rw [e44_ruzsa_elem_mod_pred hp g z, e44_ruzsa_elem_mod_pred hp g w]
      _ = (z + w) % (p - 1) := (Nat.add_mod z w (p - 1)).symm
  have hpow : g ^ (p - 1) = 1 := by
    rw [← ZMod.card_units p]
    exact pow_card_eq_one
  have hpow_mod : ∀ k : ℕ, g ^ k = g ^ (k % (p - 1)) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  have hprod_u : g ^ x * g ^ y = g ^ z * g ^ w := by
    rw [← pow_add, ← pow_add, hpow_mod (x + y), hpow_mod (z + w), hmod_eq]
  have hprod_z : ux * uy = uz * uw := by
    simpa only [ux, uy, uz, uw, Units.val_mul] using congrArg Units.val hprod_u
  have hfact : (ux - uz) * (ux - uw) = 0 := by
    have halg : (ux - uz) * (ux - uw) = ux * ux - ux * (uz + uw) + uz * uw := by ring
    rw [halg, ← hsum_z, ← hprod_z]
    ring
  rcases mul_eq_zero.mp hfact with hxz | hxw
  · have hgx : g ^ x = g ^ z := Units.ext (sub_eq_zero.mp hxz)
    have hxeq : x = z := hg_inj x z hx' hz' hgx
    have hyeq : y = w := by
      apply e44_ruzsa_elem_injOn hp g hy hw
      rw [hxeq] at habcd
      omega
    exact Or.inl ⟨by rw [hxeq], by rw [hyeq]⟩
  · have hgx : g ^ x = g ^ w := Units.ext (sub_eq_zero.mp hxw)
    have hxeq : x = w := hg_inj x w hx' hw' hgx
    have hyeq : y = z := by
      apply e44_ruzsa_elem_injOn hp g hy hz
      rw [hxeq] at habcd
      omega
    exact Or.inr ⟨by rw [hxeq], by rw [hyeq]⟩

lemma e44_sidon_extension_ruzsa_prime {N p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hpN : N ≤ p) :
    ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 (2 * p * (p - 1) + N + 1) ∧
      A ⊆ B ∧
      e44_IsSidon B ∧
      p - 1 ≤ B.card + A.card * A.card := by
  rcases e44_exists_primitive_root_units hp with ⟨g, hg_inj⟩
  have hS : e44_IsSidon (e44_ruzsa_set p g) := e44_ruzsa_set_isSidon hp g hg_inj
  rcases e44_prune_sidon A (e44_ruzsa_set p g) hS with ⟨S0, hS0_sub, hS0_sidon, hS0_card, hdiff⟩
  let M0 : ℕ := p * (p - 1)
  let t : ℕ := M0 + N + 1
  let B : Finset ℕ := A ∪ S0.image (· + t)
  have hA_le : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).2
  have hS0_le : ∀ s ∈ S0, s ≤ M0 := by
    intro s hs
    rcases Finset.mem_image.mp (hS0_sub hs) with ⟨x, _, rfl⟩
    exact le_of_lt (e44_ruzsa_elem_lt hp g x)
  have hM0_ge : 2 * N ≤ M0 := by
    dsimp [M0]
    have h2 : 2 ≤ p - 1 := by omega
    calc 2 * N ≤ 2 * p := by omega
      _ = p * 2 := by ring
      _ ≤ p * (p - 1) := Nat.mul_le_mul_left p h2
  have ht1 : 2 * N < t := by dsimp [t]; omega
  have ht2 : M0 + N < t := by dsimp [t]; omega
  have hB_sidon : e44_IsSidon B :=
    e44_IsSidon_union_shift hA hS0_sidon hA_le hS0_le ht1 ht2 hdiff
  have hB_sub : B ⊆ Finset.Icc 1 (2 * p * (p - 1) + N + 1) := by
    intro x hx
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxA | hxS
    · have hIcc := Finset.mem_Icc.mp (hA_sub hxA)
      have h2 : M0 + M0 = 2 * p * (p - 1) := by dsimp [M0]; ring
      omega
    · rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
      have hs_le := hS0_le s hs
      have h2 : M0 + M0 = 2 * p * (p - 1) := by dsimp [M0]; ring
      dsimp [t] at *
      omega
  have hB_card : B.card = A.card + S0.card :=
    e44_card_union_shift hA_le (by dsimp [t]; omega)
  have hruzsa_card : (e44_ruzsa_set p g).card = p - 1 := e44_ruzsa_set_card hp g
  refine ⟨B, hB_sub, Finset.subset_union_left, hB_sidon, ?_⟩
  omega

theorem e44_sidon_extension_inv_sqrt2 (N : ℕ) (_hN : 1 ≤ N)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 M ∧ A ⊆ B ∧ e44_IsSidon B ∧
      (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ) ≤ (B.card : ℝ) := by
  by_cases hle : 1 / Real.sqrt 2 - ε ≤ 0
  · refine ⟨N, le_rfl, A, hA_sub, Finset.Subset.refl A, hA, ?_⟩
    have h1 : (1 / Real.sqrt 2 - ε) * Real.sqrt (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (Real.sqrt_nonneg _)
    have h2 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    linarith
  · have hle' : 0 < 1 / Real.sqrt 2 - ε := lt_of_not_ge hle
    let c : ℕ := A.card * A.card
    rcases exists_nat_gt (((c : ℝ) + 1) / ε) with ⟨K, hK⟩
    rcases Nat.exists_infinite_primes (max (max N 3) K) with ⟨p, hp_ge, hp_prime⟩
    have hpN : N ≤ p := le_trans (le_trans (le_max_left N 3) (le_max_left _ K)) hp_ge
    have hp3 : 3 ≤ p := le_trans (le_trans (le_max_right N 3) (le_max_left _ K)) hp_ge
    have hpK : K ≤ p := le_trans (le_max_right _ K) hp_ge
    rcases e44_sidon_extension_ruzsa_prime hA_sub hA hp_prime hp3 hpN with
      ⟨B, hB_sub, hAB, hB_sidon, hB_card⟩
    let M : ℕ := 2 * p * (p - 1) + N + 1
    refine ⟨M, by dsimp [M]; omega, B, hB_sub, hAB, hB_sidon, ?_⟩
    have hM_le_nat : M ≤ 2 * p * p := by
      dsimp [M]
      have h1 : 2 * p * (p - 1) + 2 * p = 2 * p * p := by
        have hp1 : p - 1 + 1 = p := by omega
        calc 2 * p * (p - 1) + 2 * p = 2 * p * (p - 1 + 1) := by ring
          _ = 2 * p * p := by rw [hp1]
      omega
    have hM_le_real : (M : ℝ) ≤ 2 * (p : ℝ) ^ 2 := by
      have hcast : (M : ℝ) ≤ ((2 * p * p : ℕ) : ℝ) := by exact_mod_cast hM_le_nat
      push_cast at hcast
      nlinarith
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ Real.sqrt 2 * (p : ℝ) := by
      calc Real.sqrt (M : ℝ)
          ≤ Real.sqrt (2 * (p : ℝ) ^ 2) := Real.sqrt_le_sqrt hM_le_real
        _ = Real.sqrt 2 * Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * (p : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg p)]
    have hmul_le : (1 / Real.sqrt 2 - ε) * Real.sqrt (M : ℝ) ≤
        (1 / Real.sqrt 2 - ε) * (Real.sqrt 2 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hle')
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hmul_eq : (1 / Real.sqrt 2 - ε) * (Real.sqrt 2 * (p : ℝ)) =
        (p : ℝ) - ε * Real.sqrt 2 * (p : ℝ) := by
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
      field_simp
    have hKp : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpK
    have hdiv_lt : ((c : ℝ) + 1) / ε < (p : ℝ) := lt_of_lt_of_le hK hKp
    have hc_lt : (c : ℝ) + 1 < (p : ℝ) * ε := (div_lt_iff₀ hε).mp hdiv_lt
    have heps_le : (p : ℝ) * ε ≤ ε * Real.sqrt 2 * (p : ℝ) := by nlinarith
    have hB_card_nat : p ≤ B.card + c + 1 := by omega
    have hB_card_real : (p : ℝ) ≤ (B.card : ℝ) + (c : ℝ) + 1 := by exact_mod_cast hB_card_nat
    linarith

lemma c2_ruzsa_cyclic_shift_isSidon {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg_inj : ∀ i j : ℕ, i < p - 1 → j < p - 1 → g ^ i = g ^ j → i = j) (t : ℕ) :
    e44_IsSidon ((e44_ruzsa_set p g).image (fun x => (x + t) % (p * (p - 1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  intro y1 hy1 y2 hy2 y3 hy3 y4 hy4 hsum
  rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, rfl⟩
  rcases Finset.mem_image.mp hy3 with ⟨x3, hx3, rfl⟩
  rcases Finset.mem_image.mp hy4 with ⟨x4, hx4, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨i1, hi1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨i2, hi2, rfl⟩
  rcases Finset.mem_image.mp hx3 with ⟨i3, hi3, rfl⟩
  rcases Finset.mem_image.mp hx4 with ⟨i4, hi4, rfl⟩
  rw [Finset.mem_range] at hi1 hi2 hi3 hi4
  have hmod_p : ∀ x : ℕ, (((x + t) % (p * (p - 1)) : ℕ) : ZMod p) = (x : ZMod p) + (t : ZMod p) := by
    intro x
    have hdvd : (p : ℕ) ∣ p * (p - 1) := dvd_mul_right p (p - 1)
    rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hdvd, ZMod.natCast_mod, Nat.cast_add]
  have hzsum : ((g ^ i1 : (ZMod p)ˣ) : ZMod p) + ((g ^ i2 : (ZMod p)ˣ) : ZMod p) =
      ((g ^ i3 : (ZMod p)ˣ) : ZMod p) + ((g ^ i4 : (ZMod p)ˣ) : ZMod p) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hsum
    simp only [Nat.cast_add, hmod_p, e44_ruzsa_elem_cast_zmod hp] at hc
    linear_combination hc
  have hmod_i : ∀ i : ℕ, (e44_ruzsa_elem p g i + t) % (p * (p - 1)) ≡ i + t [MOD p - 1] := by
    intro i
    change ((e44_ruzsa_elem p g i + t) % (p * (p - 1))) % (p - 1) = (i + t) % (p - 1)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (p - 1) p), Nat.add_mod,
        e44_ruzsa_elem_mod_pred hp, ← Nat.add_mod]
  have himod : (i1 + i2) % (p - 1) = (i3 + i4) % (p - 1) := by
    have h12 : (e44_ruzsa_elem p g i1 + t) % (p * (p - 1)) +
        (e44_ruzsa_elem p g i2 + t) % (p * (p - 1)) ≡ i1 + i2 + 2 * t [MOD p - 1] := by
      have h := (hmod_i i1).add (hmod_i i2)
      rwa [show i1 + t + (i2 + t) = i1 + i2 + 2 * t by ring] at h
    have h34 : (e44_ruzsa_elem p g i3 + t) % (p * (p - 1)) +
        (e44_ruzsa_elem p g i4 + t) % (p * (p - 1)) ≡ i3 + i4 + 2 * t [MOD p - 1] := by
      have h := (hmod_i i3).add (hmod_i i4)
      rwa [show i3 + t + (i4 + t) = i3 + i4 + 2 * t by ring] at h
    have h12' : (e44_ruzsa_elem p g i3 + t) % (p * (p - 1)) +
        (e44_ruzsa_elem p g i4 + t) % (p * (p - 1)) ≡ i1 + i2 + 2 * t [MOD p - 1] := by
      rwa [hsum] at h12
    have heq : i1 + i2 + 2 * t ≡ i3 + i4 + 2 * t [MOD p - 1] := h12'.symm.trans h34
    exact Nat.ModEq.add_right_cancel' (2 * t) heq
  have hgpow : g ^ (p - 1) = 1 := by
    have hc : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    rw [← hc]
    exact pow_card_eq_one
  have hzprod : ((g ^ i1 : (ZMod p)ˣ) : ZMod p) * ((g ^ i2 : (ZMod p)ˣ) : ZMod p) =
      ((g ^ i3 : (ZMod p)ˣ) : ZMod p) * ((g ^ i4 : (ZMod p)ˣ) : ZMod p) := by
    have hpow : g ^ (i1 + i2) = g ^ (i3 + i4) := by
      have hrem : ∀ n : ℕ, g ^ n = g ^ (n % (p - 1)) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
        rw [pow_add, pow_mul, hgpow, one_pow, one_mul]
      rw [hrem (i1 + i2), hrem (i3 + i4), himod]
    have hcast := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow
    simpa only [pow_add, Units.val_mul] using hcast
  have hfac : (((g ^ i1 : (ZMod p)ˣ) : ZMod p) - ((g ^ i3 : (ZMod p)ˣ) : ZMod p)) *
      (((g ^ i1 : (ZMod p)ˣ) : ZMod p) - ((g ^ i4 : (ZMod p)ˣ) : ZMod p)) = 0 := by
    linear_combination ((g ^ i1 : (ZMod p)ˣ) : ZMod p) * hzsum - hzprod
  rcases mul_eq_zero.mp hfac with h13 | h14
  · have hu13 : g ^ i1 = g ^ i3 := Units.ext (sub_eq_zero.mp h13)
    have hi13 : i1 = i3 := hg_inj i1 i3 hi1 hi3 hu13
    subst hi13
    have hu24 : g ^ i2 = g ^ i4 := Units.ext (by linear_combination hzsum)
    have hi24 : i2 = i4 := hg_inj i2 i4 hi2 hi4 hu24
    subst hi24
    exact Or.inl ⟨rfl, rfl⟩
  · have hu14 : g ^ i1 = g ^ i4 := Units.ext (sub_eq_zero.mp h14)
    have hi14 : i1 = i4 := hg_inj i1 i4 hi1 hi4 hu14
    subst hi14
    have hu23 : g ^ i2 = g ^ i3 := Units.ext (by linear_combination hzsum)
    have hi23 : i2 = i3 := hg_inj i2 i3 hi2 hi3 hu23
    subst hi23
    exact Or.inr ⟨rfl, rfl⟩

theorem c2_toy_erdos44_card2 (N : ℕ) (_hN : 1 ≤ N) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_card : A.card ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 M ∧ A ⊆ B ∧ e44_IsSidon B ∧
      (1 - ε) * Real.sqrt (M : ℝ) ≤ (B.card : ℝ) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (N + 2) (Nat.ceil (2 / ε) + 3))
  have hpN : N + 2 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp3 : 3 ≤ p := by omega
  have hp_eps : 2 / ε ≤ (p : ℝ) := by
    have h1 : Nat.ceil (2 / ε) ≤ p := le_trans (by omega) (le_trans (le_max_right _ _) hp_ge)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg_inj⟩ := e44_exists_primitive_root_units hp
  set L := p * (p - 1) with hL_def
  have hL_pos : 0 < L := Nat.mul_pos hp.pos (by omega)
  have hNL : N < L := by
    have : p ≤ L := Nat.le_mul_of_pos_right p (by omega)
    omega
  have hNM : N ≤ L - 1 := by omega
  have hbuild : ∀ t : ℕ,
      let S := (e44_ruzsa_set p g).image (fun x => (x + t) % L)
      let B := S.erase 0
      B ⊆ Finset.Icc 1 (L - 1) ∧ e44_IsSidon B ∧
      (1 - ε) * Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by
    intro t
    dsimp only
    set S := (e44_ruzsa_set p g).image (fun x => (x + t) % L)
    set B := S.erase 0
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_erase] at hy
      rcases Finset.mem_image.mp hy.2 with ⟨x, _, rfl⟩
      rw [Finset.mem_Icc]
      have hlt : (x + t) % L < L := Nat.mod_lt _ hL_pos
      omega
    · intro a ha b hb c hc d hd hsum
      exact c2_ruzsa_cyclic_shift_isSidon hp g hg_inj t
        a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd) hsum
    · have hinj : Set.InjOn (fun x => (x + t) % L) (e44_ruzsa_set p g : Set ℕ) := by
        intro x1 hx1 x2 hx2 hEq
        rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨i2, _, rfl⟩
        have hlt1 : e44_ruzsa_elem p g i1 < L := e44_ruzsa_elem_lt hp g i1
        have hlt2 : e44_ruzsa_elem p g i2 < L := e44_ruzsa_elem_lt hp g i2
        have hmod : e44_ruzsa_elem p g i1 ≡ e44_ruzsa_elem p g i2 [MOD L] :=
          Nat.ModEq.add_right_cancel' t hEq
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact hmod
      have hS_card : S.card = p - 1 := by
        rw [Finset.card_image_of_injOn hinj, e44_ruzsa_set_card hp g]
      have hB_card : p - 2 ≤ B.card := by
        have h1 : S.card - 1 ≤ B.card := Finset.pred_card_le_card_erase
        omega
      have hsqrt_le : Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
        have hle : ((L - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
          have hnat : L - 1 ≤ p * p := by
            have : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
            omega
          exact_mod_cast (by simpa [sq] using hnat)
        calc Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
          _ = (p : ℝ) := Real.sqrt_sq (Nat.cast_nonneg p)
      have h2_le : (2 : ℝ) ≤ ε * (p : ℝ) := by
        have := (div_le_iff₀ hε).mp hp_eps
        linarith
      have hB_real : (p : ℝ) - 2 ≤ (B.card : ℝ) := by
        have hcast : ((p - 2 : ℕ) : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hB_card
        rw [Nat.cast_sub (by omega : 2 ≤ p)] at hcast
        simpa using hcast
      by_cases h1e : 0 ≤ 1 - ε
      · calc (1 - ε) * Real.sqrt ((L - 1 : ℕ) : ℝ)
            ≤ (1 - ε) * (p : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le h1e
          _ = (p : ℝ) - ε * (p : ℝ) := by ring
          _ ≤ (p : ℝ) - 2 := by linarith
          _ ≤ (B.card : ℝ) := hB_real
      · have hneg : (1 - ε) * Real.sqrt ((L - 1 : ℕ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
        exact le_trans hneg (Nat.cast_nonneg _)
  have hshift : ∃ t : ℕ, A ⊆ ((e44_ruzsa_set p g).image (fun x => (x + t) % L)).erase 0 := by
    have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine ⟨0, ?_⟩
      rw [Finset.card_eq_zero.mp h0]
      exact Finset.empty_subset _
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      have ha_mem : a ∈ Finset.Icc 1 N := hA_sub (Finset.mem_singleton_self a)
      rw [Finset.mem_Icc] at ha_mem
      have hx0_mem : e44_ruzsa_elem p g 0 ∈ e44_ruzsa_set p g :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
      have hx0_lt : e44_ruzsa_elem p g 0 < L := e44_ruzsa_elem_lt hp g 0
      refine ⟨a + L - e44_ruzsa_elem p g 0, ?_⟩
      rw [Finset.singleton_subset_iff, Finset.mem_erase]
      refine ⟨by omega, Finset.mem_image.mpr ⟨e44_ruzsa_elem p g 0, hx0_mem, ?_⟩⟩
      have hsum : e44_ruzsa_elem p g 0 + (a + L - e44_ruzsa_elem p g 0) = a + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
      have hx_mem : x ∈ Finset.Icc 1 N := hA_sub (by simp)
      have hy_mem : y ∈ Finset.Icc 1 N := hA_sub (by simp)
      rw [Finset.mem_Icc] at hx_mem hy_mem
      have hpair : ∃ a1 a2 : ℕ, ({x, y} : Finset ℕ) = {a1, a2} ∧ 1 ≤ a1 ∧ a1 < a2 ∧ a2 ≤ N := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, y, rfl, hx_mem.1, hlt, hy_mem.2⟩
        · exact ⟨y, x, Finset.pair_comm x y, hy_mem.1, hgt, hx_mem.2⟩
      rcases hpair with ⟨a1, a2, hAeq, ha1_ge, ha12, ha2_le⟩
      rw [hAeq]
      set d := a2 - a1
      have hd_pos : 0 < d := by omega
      have hd_lt_pred : d < p - 1 := by omega
      have hd_lt_p : d < p := by omega
      have hd_zmod_ne : (d : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
        have : p ≤ d := Nat.le_of_dvd hd_pos hdvd
        omega
      have hgd_ne : ((g ^ d : (ZMod p)ˣ) : ZMod p) - 1 ≠ 0 := by
        intro h0
        have h1 : g ^ d = g ^ 0 := Units.ext (by simpa [sub_eq_zero] using h0)
        have := hg_inj d 0 hd_lt_pred (by omega) h1
        omega
      set u : ZMod p := (d : ZMod p) * (((g ^ d : (ZMod p)ˣ) : ZMod p) - 1)⁻¹
      have hu_ne : u ≠ 0 := mul_ne_zero hd_zmod_ne (inv_ne_zero hgd_ne)
      set u' : (ZMod p)ˣ := Units.mk0 u hu_ne
      have hsurj : ∃ i < p - 1, g ^ i = u' := by
        have himg_card : ((Finset.range (p - 1)).image (fun i => g ^ i)).card =
            Fintype.card (ZMod p)ˣ := by
          rw [Finset.card_image_of_injOn, Finset.card_range, ZMod.card_units p]
          intro i hi j hj hEq
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          exact hg_inj i j hi hj hEq
        have huniv : (Finset.range (p - 1)).image (fun i => g ^ i) = Finset.univ :=
          Finset.eq_univ_of_card _ himg_card
        have hmem : u' ∈ (Finset.range (p - 1)).image (fun i => g ^ i) := by
          rw [huniv]; exact Finset.mem_univ _
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hgi⟩
        exact ⟨i, Finset.mem_range.mp hi, hgi⟩
      rcases hsurj with ⟨i, hi_lt, hgi⟩
      set j := (i + d) % (p - 1)
      have hj_lt : j < p - 1 := Nat.mod_lt _ (by omega)
      set xi := e44_ruzsa_elem p g i
      set xj := e44_ruzsa_elem p g j
      have hxi_lt : xi < L := e44_ruzsa_elem_lt hp g i
      have hxj_mod_pred : xj ≡ xi + d [MOD p - 1] := by
        dsimp only [xi, xj, j]
        change (e44_ruzsa_elem p g ((i + d) % (p - 1))) % (p - 1) =
            (e44_ruzsa_elem p g i + d) % (p - 1)
        rw [e44_ruzsa_elem_mod_pred hp, Nat.mod_mod, Nat.add_mod (e44_ruzsa_elem p g i),
            e44_ruzsa_elem_mod_pred hp, ← Nat.add_mod]
      have hxj_mod_p : xj ≡ xi + d [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        have hgpow : g ^ (p - 1) = 1 := by
          have hc : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
          rw [← hc]; exact pow_card_eq_one
        have hgj : g ^ j = g ^ (i + d) := by
          have hrem : g ^ (i + d) = g ^ ((i + d) % (p - 1)) := by
            conv_lhs => rw [← Nat.div_add_mod (i + d) (p - 1)]
            rw [pow_add, pow_mul, hgpow, one_pow, one_mul]
          exact hrem.symm
        rw [e44_ruzsa_elem_cast_zmod hp, hgj, pow_add, Units.val_mul, hgi,
            Nat.cast_add, e44_ruzsa_elem_cast_zmod hp, hgi]
        change u * ((g ^ d : (ZMod p)ˣ) : ZMod p) = u + (d : ZMod p)
        have hmul : u * (((g ^ d : (ZMod p)ˣ) : ZMod p) - 1) = (d : ZMod p) := by
          dsimp only [u]
          rw [mul_assoc, inv_mul_cancel₀ hgd_ne, mul_one]
        linear_combination hmul
      have hcop : Nat.Coprime p (p - 1) := by
        have h1 : p = (p - 1) + 1 := by omega
        conv_lhs => rw [h1]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p - 1))
      have hxj_mod_L : xj ≡ xi + d [MOD L] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hxj_mod_p, hxj_mod_pred⟩
      refine ⟨a1 + L - xi, ?_⟩
      intro a ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [Finset.mem_erase]
      rcases ha with ha1_eq | ha2_eq
      · rw [ha1_eq]
        refine ⟨by omega, Finset.mem_image.mpr ⟨xi,
            Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi_lt, rfl⟩, ?_⟩⟩
        have hsum : xi + (a1 + L - xi) = a1 + L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [ha2_eq]
        refine ⟨by omega, Finset.mem_image.mpr ⟨xj,
            Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩⟩
        have hmod1 : (xj + (a1 + L - xi)) % L = (xi + d + (a1 + L - xi)) % L :=
          hxj_mod_L.add_right (a1 + L - xi)
        have hsum : xi + d + (a1 + L - xi) = a2 + L := by omega
        rw [hmod1, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases hshift with ⟨t, ht⟩
  obtain ⟨hB_sub, hB_sidon, hB_card⟩ := hbuild t
  exact ⟨L - 1, hNM, _, hB_sub, ht, hB_sidon, hB_card⟩

lemma c3_exists_low_triple_shift {N p H : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hH_pos : 0 < H) (hN : N ≤ H) (h3H : 3 * H ≤ p * (p - 1))
    (u : ℕ) (hu : u < p * (p - 1)) :
    let L := p * (p - 1)
    let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
    let B := (Su.filter (· < 3 * H)).card + (Su.filter (L - 3 * H ≤ ·)).card
    ∃ t ∈ Finset.Ico (L - 2 * H) (L - H),
      H * (Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)).card
        ≤ A.card * B ^ 3 := by
  have _ := hu
  let L := p * (p - 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
  let Slow := Su.filter (· < 3 * H)
  let Shigh := Su.filter (L - 3 * H ≤ ·)
  let B := Slow.card + Shigh.card
  let T := Finset.Ico (L - 2 * H) (L - H)
  let D : ℕ → Finset ℕ := fun t =>
    Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)
  have hSu_lt : ∀ s ∈ Su, s < L := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hL_pos
  have hA_le : ∀ a ∈ A, a ≤ H := by
    intro a ha
    have := Finset.mem_Icc.mp (hA_sub ha)
    omega
  let prop (t s1 : ℕ) : Prop :=
    ∃ w : ℕ × ℕ × ℕ, w.1 ∈ A ∧ w.2.1 ∈ Su ∧ w.2.2 ∈ Su ∧ t + w.2.1 + w.2.2 = s1 + w.1
  have hmem_prop : ∀ x ∈ T.sigma D, prop x.1 x.2 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    have hs1 := (Finset.mem_filter.mp hx.2).2
    rcases hs1 with ⟨a, ha, s2, hs2, s3, hs3, heq⟩
    exact ⟨(a, s2, s3), ha, hs2, hs3, heq⟩
  classical
  let Φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ := fun x =>
    if h : prop x.1 x.2 then
      let w := Classical.choose h
      (w.1, x.2, w.2.1, w.2.2)
    else (0, 0, 0, 0)
  have hΦ_maps : ∀ x ∈ T.sigma D, Φ x ∈ A ×ˢ Shigh ×ˢ Slow ×ˢ Slow := by
    intro x hx
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have ht_mem : x.1 ∈ T := (Finset.mem_sigma.mp hx).1
    have hs1_mem : x.2 ∈ Su := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
    have ht_bnd := Finset.mem_Ico.mp ht_mem
    have hs1_lt : x.2 < L := hSu_lt x.2 hs1_mem
    dsimp only [Φ]
    rw [dif_pos hx_prop]
    rcases Classical.choose_spec hx_prop with ⟨ha, hs2, hs3, heq⟩
    have ha_le : (Classical.choose hx_prop).1 ≤ H := hA_le _ ha
    have hs1_high : L - 3 * H ≤ x.2 := by omega
    have hs2_low : (Classical.choose hx_prop).2.1 < 3 * H := by omega
    have hs3_low : (Classical.choose hx_prop).2.2 < 3 * H := by omega
    refine Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨hs1_mem, hs1_high⟩
    · exact Finset.mem_filter.mpr ⟨hs2, hs2_low⟩
    · exact Finset.mem_filter.mpr ⟨hs3, hs3_low⟩
  have hΦ_inj : Set.InjOn Φ (T.sigma D : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have hy_prop : prop y.1 y.2 := hmem_prop y hy
    dsimp only [Φ] at hxy
    rw [dif_pos hx_prop, dif_pos hy_prop] at hxy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨ha_eq, hs1_eq, hs2_eq, hs3_eq⟩
    have hxeq := (Classical.choose_spec hx_prop).2.2.2
    have hyeq := (Classical.choose_spec hy_prop).2.2.2
    have ht_eq : x.1 = y.1 := by omega
    rcases x with ⟨t1, s1⟩
    rcases y with ⟨t2, s2⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨ht_eq, hs1_eq⟩
  have hsum_le : ∑ t ∈ T, (D t).card ≤ A.card * B ^ 3 := by
    calc ∑ t ∈ T, (D t).card
        = (T.sigma D).card := (Finset.card_sigma T D).symm
      _ ≤ (A ×ˢ Shigh ×ˢ Slow ×ˢ Slow).card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
      _ = A.card * (Shigh.card * (Slow.card * Slow.card)) := by
          simp only [Finset.card_product]
      _ ≤ A.card * (B * (B * B)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = A.card * B ^ 3 := by ring
  have hT_card : T.card = H := by
    dsimp only [T]
    rw [Nat.card_Ico]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hcontra
  have hlt : ∑ _t ∈ T, (A.card * B ^ 3) < ∑ t ∈ T, (H * (D t).card) := by
    refine Finset.sum_lt_sum_of_nonempty hT_ne (fun t ht => ?_)
    by_contra hle_t
    exact hcontra ⟨t, ht, not_lt.mp hle_t⟩
  rw [Finset.sum_const, hT_card, smul_eq_mul, ← Finset.mul_sum] at hlt
  have hle : H * ∑ t ∈ T, (D t).card ≤ H * (A.card * B ^ 3) :=
    Nat.mul_le_mul_left H hsum_le
  omega

lemma c3_sidon_union_subL_shift {N L t : ℕ} {A S : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA : e44_IsSidon A)
    (hS_sub : S ⊆ Finset.range L) (hS : e44_IsSidon S) (ht : 2 * N < t) :
    let D1 := S.filter (fun s2 => ∃ s1 ∈ S, ∃ a1 ∈ A, ∃ a2 ∈ A, a2 < a1 ∧ s2 + a2 = s1 + a1)
    let D2 := S.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ S, ∃ s3 ∈ S, t + s2 + s3 = s1 + a)
    let B := A ∪ ((S \ (D1 ∪ D2)).image (· + t))
    B ⊆ Finset.Icc 1 (L + t) ∧ A ⊆ B ∧ e44_IsSidon B ∧
      S.card ≤ B.card + A.card ^ 2 + D2.card := by
  let D1 := S.filter (fun s2 => ∃ s1 ∈ S, ∃ a1 ∈ A, ∃ a2 ∈ A, a2 < a1 ∧ s2 + a2 = s1 + a1)
  let D2 := S.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ S, ∃ s3 ∈ S, t + s2 + s3 = s1 + a)
  let S' := S \ (D1 ∪ D2)
  let St := S'.image (· + t)
  let B := A ∪ St
  have hA_bnd : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N := fun a ha => Finset.mem_Icc.mp (hA_sub ha)
  have hB_sub : B ⊆ Finset.Icc 1 (L + t) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxSt
    · have := hA_bnd x hxA
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hxSt with ⟨s, hs, rfl⟩
      have hsL : s < L := Finset.mem_range.mp (hS_sub (Finset.mem_sdiff.mp hs).1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_sub_B : A ⊆ B := Finset.subset_union_left
  have h_opp : ∀ {a1 a2 s1 s2 : ℕ}, a1 ∈ A → a2 ∈ A → s1 ∈ S' → s2 ∈ S' →
      a1 + (s1 + t) = a2 + (s2 + t) → a1 = a2 ∧ s1 = s2 := by
    intro a1 a2 s1 s2 ha1 ha2 hs1 hs2 hsum
    have hs1_mem := Finset.mem_sdiff.mp hs1
    have hs2_mem := Finset.mem_sdiff.mp hs2
    rcases lt_trichotomy a1 a2 with hlt | heq | hgt
    · exfalso
      apply hs1_mem.2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hs1_mem.1, s2, hs2_mem.1, a2, ha2, a1, ha1, hlt, by omega⟩)
    · exact ⟨heq, by omega⟩
    · exfalso
      apply hs2_mem.2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hs2_mem.1, s1, hs1_mem.1, a1, ha1, a2, ha2, hgt, by omega⟩)
  have h_one : ∀ {a s1 s2 s3 : ℕ}, a ∈ A → s1 ∈ S' → s2 ∈ S' → s3 ∈ S' →
      a + (s1 + t) = (s2 + t) + (s3 + t) → False := by
    intro a s1 s2 s3 ha hs1 hs2 hs3 hsum
    have hs1_mem := Finset.mem_sdiff.mp hs1
    have hs2_mem := Finset.mem_sdiff.mp hs2
    have hs3_mem := Finset.mem_sdiff.mp hs3
    apply hs1_mem.2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hs1_mem.1, a, ha, s2, hs2_mem.1, s3, hs3_mem.1, by omega⟩)
  have hB_sidon : e44_IsSidon B := by
    intro x1 hx1 x2 hx2 x3 hx3 x4 hx4 hsum
    rcases Finset.mem_union.mp hx1 with h1 | h1 <;>
    rcases Finset.mem_union.mp hx2 with h2 | h2 <;>
    rcases Finset.mem_union.mp hx3 with h3 | h3 <;>
    rcases Finset.mem_union.mp hx4 with h4 | h4
    · exact hA x1 h1 x2 h2 x3 h3 x4 h4 hsum
    · rcases Finset.mem_image.mp h4 with ⟨s4, _, rfl⟩
      have := hA_bnd x1 h1; have := hA_bnd x2 h2; have := hA_bnd x3 h3; omega
    · rcases Finset.mem_image.mp h3 with ⟨s3, _, rfl⟩
      have := hA_bnd x1 h1; have := hA_bnd x2 h2; have := hA_bnd x4 h4; omega
    · rcases Finset.mem_image.mp h3 with ⟨s3, _, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, _, rfl⟩
      have := hA_bnd x1 h1; have := hA_bnd x2 h2; omega
    · rcases Finset.mem_image.mp h2 with ⟨s2, _, rfl⟩
      have := hA_bnd x1 h1; have := hA_bnd x3 h3; have := hA_bnd x4 h4; omega
    · rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      have ⟨ha, hs⟩ := h_opp h1 h3 hs2 hs4 hsum
      exact Or.inl ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      have ⟨ha, hs⟩ := h_opp h1 h4 hs2 hs3 (by omega)
      exact Or.inr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      exact False.elim (h_one h1 hs2 hs3 hs4 hsum)
    · rcases Finset.mem_image.mp h1 with ⟨s1, _, rfl⟩
      have := hA_bnd x2 h2; have := hA_bnd x3 h3; have := hA_bnd x4 h4; omega
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      have ⟨ha, hs⟩ := h_opp h2 h3 hs1 hs4 (by omega)
      exact Or.inr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      have ⟨ha, hs⟩ := h_opp h2 h4 hs1 hs3 (by omega)
      exact Or.inl ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      exact False.elim (h_one h2 hs1 hs3 hs4 (by omega))
    · rcases Finset.mem_image.mp h1 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, _, rfl⟩
      have := hA_bnd x3 h3; have := hA_bnd x4 h4; omega
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      exact False.elim (h_one h3 hs4 hs1 hs2 (by omega))
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      exact False.elim (h_one h4 hs3 hs1 hs2 (by omega))
    · rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨s2, hs2, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨s3, hs3, rfl⟩
      rcases Finset.mem_image.mp h4 with ⟨s4, hs4, rfl⟩
      have hs := hS s1 (Finset.mem_sdiff.mp hs1).1 s2 (Finset.mem_sdiff.mp hs2).1
        s3 (Finset.mem_sdiff.mp hs3).1 s4 (Finset.mem_sdiff.mp hs4).1 (by omega)
      rcases hs with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  let prop1 (s2 : ℕ) : Prop :=
    ∃ w : ℕ × ℕ × ℕ, w.1 ∈ S ∧ w.2.1 ∈ A ∧ w.2.2 ∈ A ∧ w.2.2 < w.2.1 ∧ s2 + w.2.2 = w.1 + w.2.1
  have hmem_prop1 : ∀ s2 ∈ D1, prop1 s2 := by
    intro s2 hs2
    rcases (Finset.mem_filter.mp hs2).2 with ⟨s1, hs1, a1, ha1, a2, ha2, hlt, heq⟩
    exact ⟨(s1, a1, a2), hs1, ha1, ha2, hlt, heq⟩
  classical
  let f1 : ℕ → ℕ × ℕ := fun s2 =>
    if h : prop1 s2 then
      let w := Classical.choose h
      (w.2.1, w.2.2)
    else (0, 0)
  have hf1_maps : ∀ s2 ∈ D1, f1 s2 ∈ A ×ˢ A := by
    intro s2 hs2
    have hp1 := hmem_prop1 s2 hs2
    dsimp only [f1]
    rw [dif_pos hp1]
    rcases Classical.choose_spec hp1 with ⟨_, ha1, ha2, _, _⟩
    exact Finset.mem_product.mpr ⟨ha1, ha2⟩
  have hf1_inj : Set.InjOn f1 (D1 : Set ℕ) := by
    intro s2 hs2 s2' hs2' hEq
    have hp1 := hmem_prop1 s2 hs2
    have hp1' := hmem_prop1 s2' hs2'
    dsimp only [f1] at hEq
    rw [dif_pos hp1, dif_pos hp1'] at hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨ha1_eq, ha2_eq⟩
    rcases Classical.choose_spec hp1 with ⟨hs1, _, _, hlt, heq1⟩
    rcases Classical.choose_spec hp1' with ⟨hs1', _, _, _, heq2⟩
    have hS_eq := hS s2 (Finset.mem_filter.mp hs2).1 (Classical.choose hp1').1 hs1'
      (Classical.choose hp1).1 hs1 s2' (Finset.mem_filter.mp hs2').1 (by omega)
    rcases hS_eq with h | h <;> omega
  have hD1_card : D1.card ≤ A.card ^ 2 := by
    calc D1.card
        ≤ (A ×ˢ A).card := Finset.card_le_card_of_injOn f1 hf1_maps hf1_inj
      _ = A.card * A.card := Finset.card_product A A
      _ = A.card ^ 2 := (sq A.card).symm
  have hS_sub_union : S ⊆ S' ∪ (D1 ∪ D2) := by
    intro x hx
    by_cases h : x ∈ D1 ∪ D2
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have hS'_card : S'.card ≤ B.card := by
    have h1 : S'.card = St.card :=
      (Finset.card_image_of_injective S' (fun _ _ h => by omega)).symm
    have h2 : St.card ≤ B.card := Finset.card_le_card Finset.subset_union_right
    omega
  have hS_card : S.card ≤ B.card + A.card ^ 2 + D2.card := by
    calc S.card
        ≤ (S' ∪ (D1 ∪ D2)).card := Finset.card_le_card hS_sub_union
      _ ≤ S'.card + (D1 ∪ D2).card := Finset.card_union_le _ _
      _ ≤ S'.card + (D1.card + D2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ B.card + A.card ^ 2 + D2.card := by omega
  exact ⟨hB_sub, hA_sub_B, hB_sidon, hS_card⟩

lemma c3_amgm_cube_nat (a b : ℕ) : 27 * (a * b ^ 2) ≤ 4 * (a + b) ^ 3 := by
  zify
  have h1 : (0 : ℤ) ≤ (a : ℤ) + 4 * b := by positivity
  have h2 : (0 : ℤ) ≤ (2 * (a : ℤ) - b) ^ 2 := sq_nonneg _
  have h3 : (0 : ℤ) ≤ ((a : ℤ) + 4 * b) * (2 * (a : ℤ) - b) ^ 2 := mul_nonneg h1 h2
  linarith

lemma c3_exists_low_triple_shift_amgm {N p H : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hH_pos : 0 < H) (hN : N ≤ H) (h3H : 3 * H ≤ p * (p - 1))
    (u : ℕ) (hu : u < p * (p - 1)) :
    let L := p * (p - 1)
    let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
    let B := (Su.filter (· < 3 * H)).card + (Su.filter (L - 3 * H ≤ ·)).card
    ∃ t ∈ Finset.Ico (L - 2 * H) (L - H),
      27 * H * (Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)).card
        ≤ 4 * A.card * B ^ 3 := by
  have _ := hu
  let L := p * (p - 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
  let Slow := Su.filter (· < 3 * H)
  let Shigh := Su.filter (L - 3 * H ≤ ·)
  let B := Slow.card + Shigh.card
  let T := Finset.Ico (L - 2 * H) (L - H)
  let D : ℕ → Finset ℕ := fun t =>
    Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)
  have hSu_lt : ∀ s ∈ Su, s < L := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hL_pos
  have hA_le : ∀ a ∈ A, a ≤ H := by
    intro a ha
    have := Finset.mem_Icc.mp (hA_sub ha)
    omega
  let prop (t s1 : ℕ) : Prop :=
    ∃ w : ℕ × ℕ × ℕ, w.1 ∈ A ∧ w.2.1 ∈ Su ∧ w.2.2 ∈ Su ∧ t + w.2.1 + w.2.2 = s1 + w.1
  have hmem_prop : ∀ x ∈ T.sigma D, prop x.1 x.2 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    have hs1 := (Finset.mem_filter.mp hx.2).2
    rcases hs1 with ⟨a, ha, s2, hs2, s3, hs3, heq⟩
    exact ⟨(a, s2, s3), ha, hs2, hs3, heq⟩
  classical
  let Φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ := fun x =>
    if h : prop x.1 x.2 then
      let w := Classical.choose h
      (w.1, x.2, w.2.1, w.2.2)
    else (0, 0, 0, 0)
  have hΦ_maps : ∀ x ∈ T.sigma D, Φ x ∈ A ×ˢ Shigh ×ˢ Slow ×ˢ Slow := by
    intro x hx
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have ht_mem : x.1 ∈ T := (Finset.mem_sigma.mp hx).1
    have hs1_mem : x.2 ∈ Su := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
    have ht_bnd := Finset.mem_Ico.mp ht_mem
    have hs1_lt : x.2 < L := hSu_lt x.2 hs1_mem
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    rw [hΦx]
    rcases Classical.choose_spec hx_prop with ⟨ha, hs2, hs3, heq⟩
    have ha_le : (Classical.choose hx_prop).1 ≤ H := hA_le _ ha
    have hs1_high : L - 3 * H ≤ x.2 := by omega
    have hs2_low : (Classical.choose hx_prop).2.1 < 3 * H := by omega
    have hs3_low : (Classical.choose hx_prop).2.2 < 3 * H := by omega
    refine Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨hs1_mem, hs1_high⟩
    · exact Finset.mem_filter.mpr ⟨hs2, hs2_low⟩
    · exact Finset.mem_filter.mpr ⟨hs3, hs3_low⟩
  have hΦ_inj : Set.InjOn Φ (T.sigma D : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have hy_prop : prop y.1 y.2 := hmem_prop y hy
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    have hΦy : Φ y = ((Classical.choose hy_prop).1, y.2,
        (Classical.choose hy_prop).2.1, (Classical.choose hy_prop).2.2) := by
      dsimp only [Φ]
      simp [hy_prop]
    rw [hΦx, hΦy] at hxy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨ha_eq, hs1_eq, hs2_eq, hs3_eq⟩
    have hxeq := (Classical.choose_spec hx_prop).2.2.2
    have hyeq := (Classical.choose_spec hy_prop).2.2.2
    have ht_eq : x.1 = y.1 := by omega
    rcases x with ⟨t1, s1⟩
    rcases y with ⟨t2, s2⟩
    dsimp only at ht_eq hs1_eq
    subst ht_eq
    subst hs1_eq
    rfl
  have hsum_le : 27 * ∑ t ∈ T, (D t).card ≤ 4 * A.card * B ^ 3 := by
    have hbase : ∑ t ∈ T, (D t).card ≤ A.card * (Shigh.card * Slow.card ^ 2) := by
      calc ∑ t ∈ T, (D t).card
          = (T.sigma D).card := (Finset.card_sigma T D).symm
        _ ≤ (A ×ˢ Shigh ×ˢ Slow ×ˢ Slow).card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
        _ = A.card * (Shigh.card * (Slow.card * Slow.card)) := by
            simp only [Finset.card_product]
        _ = A.card * (Shigh.card * Slow.card ^ 2) := by ring
    have hamgm : 27 * (Shigh.card * Slow.card ^ 2) ≤ 4 * (Shigh.card + Slow.card) ^ 3 :=
      c3_amgm_cube_nat Shigh.card Slow.card
    have hB_eq : Shigh.card + Slow.card = B := by dsimp only [B]; omega
    rw [hB_eq] at hamgm
    calc 27 * ∑ t ∈ T, (D t).card
        ≤ 27 * (A.card * (Shigh.card * Slow.card ^ 2)) := Nat.mul_le_mul_left 27 hbase
      _ = A.card * (27 * (Shigh.card * Slow.card ^ 2)) := by ring
      _ ≤ A.card * (4 * B ^ 3) := Nat.mul_le_mul_left A.card hamgm
      _ = 4 * A.card * B ^ 3 := by ring
  have hT_card : T.card = H := by
    dsimp only [T]
    rw [Nat.card_Ico]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hcontra
  have hlt : ∑ _t ∈ T, (4 * A.card * B ^ 3) < ∑ t ∈ T, (27 * H * (D t).card) := by
    refine Finset.sum_lt_sum_of_nonempty hT_ne (fun t ht => ?_)
    by_contra hle_t
    exact hcontra ⟨t, ht, not_lt.mp hle_t⟩
  rw [Finset.sum_const, hT_card, smul_eq_mul, ← Finset.mul_sum] at hlt
  have hle : H * (27 * ∑ t ∈ T, (D t).card) ≤ H * (4 * A.card * B ^ 3) :=
    Nat.mul_le_mul_left H hsum_le
  have heq : 27 * H * ∑ t ∈ T, (D t).card = H * (27 * ∑ t ∈ T, (D t).card) := by ring
  omega

lemma c3_exists_low_triple_shift_width {N p H W : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hH_pos : 0 < H) (hW_ge : 2 * H + N ≤ W) (hW_le : W ≤ p * (p - 1))
    (u : ℕ) (hu : u < p * (p - 1)) :
    let L := p * (p - 1)
    let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
    let B := (Su.filter (· < W)).card + (Su.filter (L - W ≤ ·)).card
    ∃ t ∈ Finset.Ico (L - 2 * H) (L - H),
      27 * H * (Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)).card
        ≤ 4 * A.card * B ^ 3 := by
  have _ := hu
  let L := p * (p - 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
  let Slow := Su.filter (· < W)
  let Shigh := Su.filter (L - W ≤ ·)
  let B := Slow.card + Shigh.card
  let T := Finset.Ico (L - 2 * H) (L - H)
  let D : ℕ → Finset ℕ := fun t =>
    Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)
  have hSu_lt : ∀ s ∈ Su, s < L := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hL_pos
  have hA_le : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).2
  let prop (t s1 : ℕ) : Prop :=
    ∃ w : ℕ × ℕ × ℕ, w.1 ∈ A ∧ w.2.1 ∈ Su ∧ w.2.2 ∈ Su ∧ t + w.2.1 + w.2.2 = s1 + w.1
  have hmem_prop : ∀ x ∈ T.sigma D, prop x.1 x.2 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    have hs1 := (Finset.mem_filter.mp hx.2).2
    rcases hs1 with ⟨a, ha, s2, hs2, s3, hs3, heq⟩
    exact ⟨(a, s2, s3), ha, hs2, hs3, heq⟩
  classical
  let Φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ := fun x =>
    if h : prop x.1 x.2 then
      let w := Classical.choose h
      (w.1, x.2, w.2.1, w.2.2)
    else (0, 0, 0, 0)
  have hΦ_maps : ∀ x ∈ T.sigma D, Φ x ∈ A ×ˢ Shigh ×ˢ Slow ×ˢ Slow := by
    intro x hx
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have ht_mem : x.1 ∈ T := (Finset.mem_sigma.mp hx).1
    have hs1_mem : x.2 ∈ Su := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
    have ht_bnd := Finset.mem_Ico.mp ht_mem
    have hs1_lt : x.2 < L := hSu_lt x.2 hs1_mem
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    rw [hΦx]
    rcases Classical.choose_spec hx_prop with ⟨ha, hs2, hs3, heq⟩
    have ha_le : (Classical.choose hx_prop).1 ≤ N := hA_le _ ha
    have hs1_high : L - W ≤ x.2 := by omega
    have hs2_low : (Classical.choose hx_prop).2.1 < W := by omega
    have hs3_low : (Classical.choose hx_prop).2.2 < W := by omega
    refine Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨hs1_mem, hs1_high⟩
    · exact Finset.mem_filter.mpr ⟨hs2, hs2_low⟩
    · exact Finset.mem_filter.mpr ⟨hs3, hs3_low⟩
  have hΦ_inj : Set.InjOn Φ (T.sigma D : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have hy_prop : prop y.1 y.2 := hmem_prop y hy
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    have hΦy : Φ y = ((Classical.choose hy_prop).1, y.2,
        (Classical.choose hy_prop).2.1, (Classical.choose hy_prop).2.2) := by
      dsimp only [Φ]
      simp [hy_prop]
    rw [hΦx, hΦy] at hxy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨ha_eq, hs1_eq, hs2_eq, hs3_eq⟩
    have hxeq := (Classical.choose_spec hx_prop).2.2.2
    have hyeq := (Classical.choose_spec hy_prop).2.2.2
    have ht_eq : x.1 = y.1 := by omega
    rcases x with ⟨t1, s1⟩
    rcases y with ⟨t2, s2⟩
    dsimp only at ht_eq hs1_eq
    subst ht_eq
    subst hs1_eq
    rfl
  have hsum_le : 27 * ∑ t ∈ T, (D t).card ≤ 4 * A.card * B ^ 3 := by
    have hbase : ∑ t ∈ T, (D t).card ≤ A.card * (Shigh.card * Slow.card ^ 2) := by
      calc ∑ t ∈ T, (D t).card
          = (T.sigma D).card := (Finset.card_sigma T D).symm
        _ ≤ (A ×ˢ Shigh ×ˢ Slow ×ˢ Slow).card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
        _ = A.card * (Shigh.card * (Slow.card * Slow.card)) := by
            simp only [Finset.card_product]
        _ = A.card * (Shigh.card * Slow.card ^ 2) := by ring
    have hamgm : 27 * (Shigh.card * Slow.card ^ 2) ≤ 4 * (Shigh.card + Slow.card) ^ 3 :=
      c3_amgm_cube_nat Shigh.card Slow.card
    have hB_eq : Shigh.card + Slow.card = B := by dsimp only [B]; omega
    rw [hB_eq] at hamgm
    calc 27 * ∑ t ∈ T, (D t).card
        ≤ 27 * (A.card * (Shigh.card * Slow.card ^ 2)) := Nat.mul_le_mul_left 27 hbase
      _ = A.card * (27 * (Shigh.card * Slow.card ^ 2)) := by ring
      _ ≤ A.card * (4 * B ^ 3) := Nat.mul_le_mul_left A.card hamgm
      _ = 4 * A.card * B ^ 3 := by ring
  have hT_card : T.card = H := by
    dsimp only [T]
    rw [Nat.card_Ico]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hcontra
  have hlt : ∑ _t ∈ T, (4 * A.card * B ^ 3) < ∑ t ∈ T, (27 * H * (D t).card) := by
    refine Finset.sum_lt_sum_of_nonempty hT_ne (fun t ht => ?_)
    by_contra hle_t
    exact hcontra ⟨t, ht, not_lt.mp hle_t⟩
  rw [Finset.sum_const, hT_card, smul_eq_mul, ← Finset.mul_sum] at hlt
  have hle : H * (27 * ∑ t ∈ T, (D t).card) ≤ H * (4 * A.card * B ^ 3) :=
    Nat.mul_le_mul_left H hsum_le
  have heq : 27 * H * ∑ t ∈ T, (D t).card = H * (27 * ∑ t ∈ T, (D t).card) := by ring
  omega

lemma c3_exists_low_triple_shift_alpha32 {N p H W : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hH_pos : 0 < H) (hW_ge : 3 * H + N ≤ W) (hW_le : W ≤ p * (p - 1))
    (u : ℕ) (hu : u < p * (p - 1)) :
    let L := p * (p - 1)
    let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
    let B := (Su.filter (· < W)).card + (Su.filter (L - W ≤ ·)).card
    ∃ t ∈ Finset.Ico (L - 3 * H) (L - 2 * H),
      27 * H * (Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)).card
        ≤ 4 * A.card * B ^ 3 := by
  have _ := hu
  let L := p * (p - 1)
  have hp2 : 2 ≤ p := hp.two_le
  have hL_pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  let Su := (e44_ruzsa_set p g).image (fun x => (x + u) % L)
  let Slow := Su.filter (· < W)
  let Shigh := Su.filter (L - W ≤ ·)
  let B := Slow.card + Shigh.card
  let T := Finset.Ico (L - 3 * H) (L - 2 * H)
  let D : ℕ → Finset ℕ := fun t =>
    Su.filter (fun s1 => ∃ a ∈ A, ∃ s2 ∈ Su, ∃ s3 ∈ Su, t + s2 + s3 = s1 + a)
  have hSu_lt : ∀ s ∈ Su, s < L := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hL_pos
  have hA_le : ∀ a ∈ A, a ≤ N := fun a ha => (Finset.mem_Icc.mp (hA_sub ha)).2
  let prop (t s1 : ℕ) : Prop :=
    ∃ w : ℕ × ℕ × ℕ, w.1 ∈ A ∧ w.2.1 ∈ Su ∧ w.2.2 ∈ Su ∧ t + w.2.1 + w.2.2 = s1 + w.1
  have hmem_prop : ∀ x ∈ T.sigma D, prop x.1 x.2 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    have hs1 := (Finset.mem_filter.mp hx.2).2
    rcases hs1 with ⟨a, ha, s2, hs2, s3, hs3, heq⟩
    exact ⟨(a, s2, s3), ha, hs2, hs3, heq⟩
  classical
  let Φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ := fun x =>
    if h : prop x.1 x.2 then
      let w := Classical.choose h
      (w.1, x.2, w.2.1, w.2.2)
    else (0, 0, 0, 0)
  have hΦ_maps : ∀ x ∈ T.sigma D, Φ x ∈ A ×ˢ Shigh ×ˢ Slow ×ˢ Slow := by
    intro x hx
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have ht_mem : x.1 ∈ T := (Finset.mem_sigma.mp hx).1
    have hs1_mem : x.2 ∈ Su := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1
    have ht_bnd := Finset.mem_Ico.mp ht_mem
    have hs1_lt : x.2 < L := hSu_lt x.2 hs1_mem
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    rw [hΦx]
    rcases Classical.choose_spec hx_prop with ⟨ha, hs2, hs3, heq⟩
    have ha_le : (Classical.choose hx_prop).1 ≤ N := hA_le _ ha
    have hs1_high : L - W ≤ x.2 := by omega
    have hs2_low : (Classical.choose hx_prop).2.1 < W := by omega
    have hs3_low : (Classical.choose hx_prop).2.2 < W := by omega
    refine Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨hs1_mem, hs1_high⟩
    · exact Finset.mem_filter.mpr ⟨hs2, hs2_low⟩
    · exact Finset.mem_filter.mpr ⟨hs3, hs3_low⟩
  have hΦ_inj : Set.InjOn Φ (T.sigma D : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    have hx_prop : prop x.1 x.2 := hmem_prop x hx
    have hy_prop : prop y.1 y.2 := hmem_prop y hy
    have hΦx : Φ x = ((Classical.choose hx_prop).1, x.2,
        (Classical.choose hx_prop).2.1, (Classical.choose hx_prop).2.2) := by
      dsimp only [Φ]
      simp [hx_prop]
    have hΦy : Φ y = ((Classical.choose hy_prop).1, y.2,
        (Classical.choose hy_prop).2.1, (Classical.choose hy_prop).2.2) := by
      dsimp only [Φ]
      simp [hy_prop]
    rw [hΦx, hΦy] at hxy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨ha_eq, hs1_eq, hs2_eq, hs3_eq⟩
    have hxeq := (Classical.choose_spec hx_prop).2.2.2
    have hyeq := (Classical.choose_spec hy_prop).2.2.2
    have ht_eq : x.1 = y.1 := by omega
    rcases x with ⟨t1, s1⟩
    rcases y with ⟨t2, s2⟩
    dsimp only at ht_eq hs1_eq
    subst ht_eq
    subst hs1_eq
    rfl
  have hsum_le : 27 * ∑ t ∈ T, (D t).card ≤ 4 * A.card * B ^ 3 := by
    have hbase : ∑ t ∈ T, (D t).card ≤ A.card * (Shigh.card * Slow.card ^ 2) := by
      calc ∑ t ∈ T, (D t).card
          = (T.sigma D).card := (Finset.card_sigma T D).symm
        _ ≤ (A ×ˢ Shigh ×ˢ Slow ×ˢ Slow).card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
        _ = A.card * (Shigh.card * (Slow.card * Slow.card)) := by
            simp only [Finset.card_product]
        _ = A.card * (Shigh.card * Slow.card ^ 2) := by ring
    have hamgm : 27 * (Shigh.card * Slow.card ^ 2) ≤ 4 * (Shigh.card + Slow.card) ^ 3 :=
      c3_amgm_cube_nat Shigh.card Slow.card
    have hB_eq : Shigh.card + Slow.card = B := by dsimp only [B]; omega
    rw [hB_eq] at hamgm
    calc 27 * ∑ t ∈ T, (D t).card
        ≤ 27 * (A.card * (Shigh.card * Slow.card ^ 2)) := Nat.mul_le_mul_left 27 hbase
      _ = A.card * (27 * (Shigh.card * Slow.card ^ 2)) := by ring
      _ ≤ A.card * (4 * B ^ 3) := Nat.mul_le_mul_left A.card hamgm
      _ = 4 * A.card * B ^ 3 := by ring
  have hT_card : T.card = H := by
    dsimp only [T]
    rw [Nat.card_Ico]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hcontra
  have hlt : ∑ _t ∈ T, (4 * A.card * B ^ 3) < ∑ t ∈ T, (27 * H * (D t).card) := by
    refine Finset.sum_lt_sum_of_nonempty hT_ne (fun t ht => ?_)
    by_contra hle_t
    exact hcontra ⟨t, ht, not_lt.mp hle_t⟩
  rw [Finset.sum_const, hT_card, smul_eq_mul, ← Finset.mul_sum] at hlt
  have hle : H * (27 * ∑ t ∈ T, (D t).card) ≤ H * (4 * A.card * B ^ 3) :=
    Nat.mul_le_mul_left H hsum_le
  have heq : 27 * H * ∑ t ∈ T, (D t).card = H * (27 * ∑ t ∈ T, (D t).card) := by ring
  omega

lemma c4_add_mod_inj (L t : ℕ) :
    Set.InjOn (fun x => (x + t) % L) (Finset.range L : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have h1 : x + t ≡ y + t [MOD L] := hxy
  have h2 : x ≡ y [MOD L] := Nat.ModEq.add_right_cancel' t h1
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2

lemma c4_card_filter_add_mod {L H : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range L) (hH : H ≤ L) :
    ∑ t ∈ Finset.range L, ((S.image (fun x => (x + t) % L)).filter (· < H)).card =
      S.card * H := by
  have hterm : ∀ t ∈ Finset.range L,
      ((S.image (fun x => (x + t) % L)).filter (· < H)).card =
        (S.filter (fun x => (x + t) % L < H)).card := by
    intro t _
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn
      ((c4_add_mod_inj L t).mono (fun x hx => hS (Finset.mem_of_mem_filter x hx)))
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ S, ∑ t ∈ Finset.range L, (if (x + t) % L < H then 1 else 0) = H := by
    intro x hx
    have hxL : x < L := Finset.mem_range.mp (hS hx)
    rw [← Finset.card_filter]
    have hbij : (Finset.range L).image (fun t => (x + t) % L) = Finset.range L := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · rw [Finset.card_image_of_injOn]
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have h1 : x + a ≡ x + b [MOD L] := hab
        have h2 : a ≡ b [MOD L] := Nat.ModEq.add_left_cancel' x h1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    have hcard : ((Finset.range L).filter (fun t => (x + t) % L < H)).card =
        (((Finset.range L).image (fun t => (x + t) % L)).filter (· < H)).card := by
      rw [Finset.filter_image]
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : x + a ≡ x + b [MOD L] := hab
      have h2 : a ≡ b [MOD L] := Nat.ModEq.add_left_cancel' x h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h2
    rw [hcard, hbij]
    have hsub : (Finset.range L).filter (· < H) = Finset.range H := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsub, Finset.card_range]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

lemma c4_exists_balanced_cyclic_shift {L W : ℕ} {S : Finset ℕ}
    (hL : 0 < L) (hS : S ⊆ Finset.range L) (hW : W ≤ L) :
    ∃ u < L,
      L * (((S.image (fun x => (x + u) % L)).filter (· < W)).card +
           ((S.image (fun x => (x + u) % L)).filter (L - W ≤ ·)).card) ≤
        2 * S.card * W := by
  have hsum1 : ∑ u ∈ Finset.range L,
      ((S.image (fun x => (x + u) % L)).filter (· < W)).card = S.card * W :=
    c4_card_filter_add_mod hS hW
  have hterm2 : ∀ u ∈ Finset.range L,
      ((S.image (fun x => (x + u) % L)).filter (L - W ≤ ·)).card =
        ((S.image (fun x => (x + ((u + W) % L)) % L)).filter (· < W)).card := by
    intro u _
    have hshift : ∀ x ∈ S, (L - W ≤ (x + u) % L) ↔ ((x + (u + W) % L) % L < W) := by
      intro x _
      have hmod : (x + (u + W) % L) % L = ((x + u) % L + W) % L := by
        rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mod_add_mod]
      rw [hmod]
      have hy : (x + u) % L < L := Nat.mod_lt _ hL
      by_cases hge : L - W ≤ (x + u) % L
      · have hsub : ((x + u) % L + W) % L = (x + u) % L + W - L := by
          have h1 : L ≤ (x + u) % L + W := by omega
          have h2 : (x + u) % L + W - L < L := by omega
          rw [← Nat.mod_eq_of_lt h2]
          conv_lhs => rw [show (x + u) % L + W = ((x + u) % L + W - L) + L by omega]
          rw [Nat.add_mod_right]
        rw [hsub]
        omega
      · have hlt : (x + u) % L + W < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
    rw [Finset.filter_image, Finset.filter_image]
    rw [Finset.card_image_of_injOn ((c4_add_mod_inj L u).mono (fun x hx => hS (Finset.mem_of_mem_filter x hx)))]
    rw [Finset.card_image_of_injOn ((c4_add_mod_inj L ((u + W) % L)).mono (fun x hx => hS (Finset.mem_of_mem_filter x hx)))]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hshift x hx).mp h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hshift x hx).mpr h⟩
  have hsum2 : ∑ u ∈ Finset.range L,
      ((S.image (fun x => (x + u) % L)).filter (L - W ≤ ·)).card = S.card * W := by
    rw [Finset.sum_congr rfl hterm2]
    have hbij : ∑ u ∈ Finset.range L,
        ((S.image (fun x => (x + ((u + W) % L)) % L)).filter (· < W)).card =
      ∑ v ∈ Finset.range L,
        ((S.image (fun x => (x + v) % L)).filter (· < W)).card := by
      refine Finset.sum_bij (fun u _ => (u + W) % L) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_range.mpr (Nat.mod_lt _ hL)
      · intro a ha b hb hab
        exact c4_add_mod_inj L W ha hb hab
      · intro v hv
        have hvL : v < L := Finset.mem_range.mp hv
        refine ⟨(v + (L - W % L)) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
        have hWlt : W % L < L := Nat.mod_lt _ hL
        have h1 : ((v + (L - W % L)) % L + W) % L = (v + (L - W % L) + W % L) % L := by
          rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
        rw [h1]
        have h2 : v + (L - W % L) + W % L = v + L := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hvL]
      · intro u _; rfl
    rw [hbij]
    exact hsum1
  have htot : ∑ u ∈ Finset.range L,
      (((S.image (fun x => (x + u) % L)).filter (· < W)).card +
       ((S.image (fun x => (x + u) % L)).filter (L - W ≤ ·)).card) = 2 * S.card * W := by
    rw [Finset.sum_add_distrib, hsum1, hsum2]
    ring
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hge : ∑ u ∈ Finset.range L,
      (L * (((S.image (fun x => (x + u) % L)).filter (· < W)).card +
            ((S.image (fun x => (x + u) % L)).filter (L - W ≤ ·)).card)) >
      ∑ _u ∈ Finset.range L, (2 * S.card * W) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    intro u hu
    exact h u (Finset.mem_range.mp hu)
  rw [← Finset.mul_sum, htot, Finset.sum_const, Finset.card_range, smul_eq_mul] at hge
  omega

lemma c6_subL_deletion_budget {k N p L H B_cnt D2 : ℕ}
    (hk : 1 ≤ k)
    (hp : 200000 * k ^ 3 + 4000 * k * N + 40000 ≤ p)
    (hL : L = p * (p - 1))
    (hH_pos : 0 < H)
    (hH_up : 2000 * k * H ≤ L)
    (hH_lo : 99 * L ≤ 200000 * k * H)
    (hB : L * B_cnt ≤ 2 * (p - 1) * (4 * H))
    (hD2 : 27 * H * D2 ≤ 4 * k * B_cnt ^ 3) :
    8 * p * (k ^ 2 + D2) + 4 * p ≤ H := by
  have hp_pos : 0 < p := by omega
  have hp1_pos : 0 < p - 1 := by omega
  have hPB : p * B_cnt ≤ 8 * H := by
    have h1 : (p - 1) * (p * B_cnt) ≤ (p - 1) * (8 * H) := by
      rw [hL] at hB
      linarith
    exact Nat.le_of_mul_le_mul_left h1 hp1_pos
  have hL_le_p2 : L ≤ p ^ 2 := by
    rw [hL, sq]
    exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have h2000kH_le_p2 : 2000 * k * H ≤ p ^ 2 := le_trans hH_up hL_le_p2
  have hcube : (p * B_cnt) ^ 3 ≤ (8 * H) ^ 3 := Nat.pow_le_pow_left hPB 3
  have hD2_step1 : H * (27 * p ^ 3 * D2) ≤ H * (2048 * k * H ^ 2) := by
    have hmul : p ^ 3 * (27 * H * D2) ≤ p ^ 3 * (4 * k * B_cnt ^ 3) :=
      Nat.mul_le_mul_left (p ^ 3) hD2
    have hlhs : H * (27 * p ^ 3 * D2) = p ^ 3 * (27 * H * D2) := by ring
    have hrhs1 : p ^ 3 * (4 * k * B_cnt ^ 3) = 4 * k * (p * B_cnt) ^ 3 := by ring
    have hrhs2 : 4 * k * (p * B_cnt) ^ 3 ≤ 4 * k * (8 * H) ^ 3 :=
      Nat.mul_le_mul_left (4 * k) hcube
    have hrhs3 : 4 * k * (8 * H) ^ 3 = H * (2048 * k * H ^ 2) := by ring
    omega
  have hD2_step2 : 27 * p ^ 3 * D2 ≤ 2048 * k * H ^ 2 :=
    Nat.le_of_mul_le_mul_left hD2_step1 hH_pos
  have hD2_step3 : p ^ 2 * (54000 * p * D2) ≤ p ^ 2 * (2048 * H) := by
    have h1 : 2000 * (27 * p ^ 3 * D2) ≤ 2000 * (2048 * k * H ^ 2) :=
      Nat.mul_le_mul_left 2000 hD2_step2
    have h2 : 2000 * (2048 * k * H ^ 2) = 2048 * H * (2000 * k * H) := by ring
    have h3 : 2048 * H * (2000 * k * H) ≤ 2048 * H * p ^ 2 :=
      Nat.mul_le_mul_left (2048 * H) h2000kH_le_p2
    have h4 : p ^ 2 * (54000 * p * D2) = 2000 * (27 * p ^ 3 * D2) := by ring
    have h5 : 2048 * H * p ^ 2 = p ^ 2 * (2048 * H) := by ring
    omega
  have hD2_step4 : 54000 * p * D2 ≤ 2048 * H :=
    Nat.le_of_mul_le_mul_left hD2_step3 (by positivity)
  have hD2_final : 3 * (8 * p * D2) ≤ H := by
    nlinarith
  have hk2_pos : 1 ≤ k ^ 2 := by nlinarith
  have hD1_step1 : 200000 * k * (36 * p * k ^ 2) ≤ 200000 * k * (2 * H) := by
    have hp_sub : 200000 * k ^ 3 ≤ p - 1 := by omega
    have h1 : 7200000 * k ^ 3 ≤ 198 * (p - 1) := by nlinarith
    have h2 : p * (7200000 * k ^ 3) ≤ p * (198 * (p - 1)) :=
      Nat.mul_le_mul_left p h1
    have h3 : p * (198 * (p - 1)) = 2 * (99 * L) := by rw [hL]; ring
    have h4 : 2 * (99 * L) ≤ 2 * (200000 * k * H) := Nat.mul_le_mul_left 2 hH_lo
    have h5 : 200000 * k * (36 * p * k ^ 2) = p * (7200000 * k ^ 3) := by ring
    have h6 : 2 * (200000 * k * H) = 200000 * k * (2 * H) := by ring
    omega
  have hD1_final : 36 * p * k ^ 2 ≤ 2 * H :=
    Nat.le_of_mul_le_mul_left hD1_step1 (by omega)
  have h12 : 3 * (8 * p * k ^ 2 + 4 * p) ≤ 36 * p * k ^ 2 := by nlinarith
  have hcomb : 3 * (8 * p * (k ^ 2 + D2) + 4 * p) ≤ 3 * H := by nlinarith
  omega

lemma c6_subL_density_gain_nat {k p L H M B_card D : ℕ}
    (hp : 1 ≤ p)
    (hL : L = p * (p - 1))
    (hH_le : H ≤ L)
    (hH_lo : 99 * L ≤ 200000 * k * H)
    (hM : M ≤ 2 * L - H)
    (hB : p - 1 ≤ B_card + D)
    (hD : 8 * p * D + 4 * p ≤ H) :
    (16000 * k + 1) * M ≤ 2 * (16000 * k) * (B_card * B_card) := by
  have hD_le : D ≤ p - 1 := by
    have h1 : 8 * p * D ≤ p * (p - 1) := by omega
    have h2 : p * (8 * D) ≤ p * (p - 1) := by linarith
    have h3 : 8 * D ≤ p - 1 := Nat.le_of_mul_le_mul_left h2 (by omega)
    omega
  set q := p - 1 - D
  have hqB : q ≤ B_card := by omega
  have hqD : q + D = p - 1 := by omega
  have h4L : 4 * L ≤ 4 * (q * q) + H := by
    have hL_eq : L = (p - 1) * (p - 1) + (p - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hL]
      nlinarith
    have hsq : (p - 1) * (p - 1) = q * q + 2 * q * D + D * D := by
      rw [← hqD]
      ring
    have hqd : 2 * q + D ≤ 2 * p := by omega
    have hcross : 4 * (2 * q * D + D * D) ≤ 8 * p * D := by
      have : 4 * (2 * q * D + D * D) = 4 * D * (2 * q + D) := by ring
      rw [this]
      nlinarith
    nlinarith
  have h2L : 2 * L ≤ 8000 * k * H := by
    nlinarith
  have hstep1 : 32000 * k * L ≤ 32000 * k * (q * q) + 8000 * k * H := by
    have := Nat.mul_le_mul_left (8000 * k) h4L
    nlinarith
  have hstep2 : (16000 * k + 1) * M + (16000 * k + 1) * H ≤ (16000 * k + 1) * (2 * L) := by
    have hMH : M + H ≤ 2 * L := by omega
    have := Nat.mul_le_mul_left (16000 * k + 1) hMH
    nlinarith
  have hstep3 : (16000 * k + 1) * (2 * L) ≤ 32000 * k * (q * q) + (16000 * k + 1) * H := by
    nlinarith
  have hstep4 : (16000 * k + 1) * M ≤ 32000 * k * (q * q) := by
    omega
  have hqB2 : q * q ≤ B_card * B_card := Nat.mul_le_mul hqB hqB
  nlinarith

lemma c6_subL_div_sandwich {k N p : ℕ}
    (hk : 1 ≤ k) (_hN : 1 ≤ N)
    (hp : 200000 * k ^ 3 + 4000 * k * N + 40000 ≤ p) :
    let L := p * (p - 1)
    let H := L / (2000 * k)
    0 < H ∧
    2000 * k * H ≤ L ∧
    99 * L ≤ 200000 * k * H ∧
    3 * H + N ≤ 4 * H ∧
    4 * H ≤ L ∧
    2 * N < L - 3 * H ∧
    H ≤ L := by
  intro L H
  have hk_pos : 0 < 2000 * k := by omega
  have hp_ge : 40000 ≤ p := by omega
  have hk_le_k3 : k ≤ k ^ 3 := by
    have hk2 : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
    have : k * k ≤ k * k * k := Nat.le_mul_of_pos_right (k * k) (by omega)
    have hpow : k ^ 3 = k * k * k := by ring
    omega
  have h200k_le_p : 200000 * k ≤ p := by
    have : 200000 * k ≤ 200000 * k ^ 3 := Nat.mul_le_mul_left 200000 hk_le_k3
    omega
  have h200k_le_L : 200000 * k ≤ L := by
    have hp1 : 1 ≤ p - 1 := by omega
    have hle : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p hp1
    exact le_trans h200k_le_p hle
  have hH_pos : 0 < H := Nat.div_pos (by omega) hk_pos
  have hH_up : 2000 * k * H ≤ L := Nat.mul_div_le L (2000 * k)
  have hdiv_mod : 2000 * k * H + L % (2000 * k) = L := Nat.div_add_mod L (2000 * k)
  have hmod_lt : L % (2000 * k) < 2000 * k := Nat.mod_lt L hk_pos
  have hH_lo : 99 * L ≤ 200000 * k * H := by
    nlinarith
  have hN_le_H : N ≤ H := by
    have h1 : 2000 * k * N ≤ p := by nlinarith
    have h2 : 2000 * k * N ≤ L := le_trans h1 (Nat.le_mul_of_pos_right p (by omega))
    exact (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact h2)
  have h6H_le_L : 6 * H ≤ L := by
    have h6 : 6 * H ≤ 2000 * k * H := Nat.mul_le_mul_right H (by omega)
    exact le_trans h6 hH_up
  have h4H_le_L : 4 * H ≤ L := by omega
  have h2N_lt : 2 * N < L - 3 * H := by omega
  refine ⟨hH_pos, hH_up, hH_lo, ?_, h4H_le_L, h2N_lt, ?_⟩ <;> omega
