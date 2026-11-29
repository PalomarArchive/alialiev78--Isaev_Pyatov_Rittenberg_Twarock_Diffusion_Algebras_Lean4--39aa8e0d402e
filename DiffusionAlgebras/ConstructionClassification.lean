module

public import DiffusionAlgebras.ActiveCore
public import DiffusionAlgebras.AIMixed
public import DiffusionAlgebras.BlendingNecessity
public import DiffusionAlgebras.ClassificationSufficiency
public import DiffusionAlgebras.CanonicalBlocks
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Order

/-! The five families of Pyatov and Twarock in canonical rate coordinates.

An inactive block is a connected component for the reverse rates. The
descriptions use signed differences in mixed rates because these encode
both orders of the active and inactive generators.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

def InactiveMember (p : Parameters I K) (C : p.InactiveComponent) (a : I) : Prop :=
  p.x a = 0 ∧ p.inactiveComponent a = C

def ThreeActive (p : Parameters I K) : Prop :=
  ∃ a b c : p.Active, a < b ∧ b < c

def AIConstructionFamily (p : Parameters I K) : Prop :=
  p.ThreeActive ∧ p.activeCore.PureAI ∧
    ∀ C, (∃ a, p.InactiveMember C a) →
      p.OneWayFamily C (fun _ => 0) ∨
        (¬ p.IsOneWayBlock C ∧ ∀ a, p.InactiveMember C a →
          ∃ g : K, g ≠ 0 ∧ ∀ i, p.x i ≠ 0 → p.g i a = g ∧ p.g a i = g)

def AIIConstructionFamily (p : Parameters I K) : Prop :=
  p.ThreeActive ∧ ∃ potential : I → K,
    (∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 →
      p.g i j = potential i - potential j ∧ p.g j i = 0) ∧
    (∀ C, (∃ a, p.InactiveMember C a) → p.OneWayFamily C potential)

def BConstructionFamily (p : Parameters I K) : Prop :=
  ∃ i j, i < j ∧ p.x i ≠ 0 ∧ p.x j ≠ 0 ∧
    (∀ k, p.x k ≠ 0 → k = i ∨ k = j) ∧
    ∃ potential : I → K, potential i - potential j = p.g i j - p.g j i ∧
      ∀ C, (∃ a, p.InactiveMember C a) →
        p.OneWayFamily C potential ∨
          (¬ p.IsOneWayBlock C ∧ ∀ a, p.InactiveMember C a →
            p.g i a = p.g a j ∧ p.g a i = p.g j a ∧
            p.mixedDifference i a = p.g i j - p.g j i ∧
            p.mixedDifference j a = -(p.g i j - p.g j i))

def CConstructionFamily (p : Parameters I K) : Prop :=
  ∃ i, p.x i ≠ 0 ∧ (∀ j, p.x j ≠ 0 → j = i) ∧
    ∀ C, ∃ offset : K, ∀ a, p.InactiveMember C a → p.mixedDifference i a = offset

def DConstructionFamily (p : Parameters I K) : Prop := ∀ i, p.x i = 0

/-- Equations (31)–(35) over the canonical inactive components, with the two
orientations of the one-way blocks expressed by signed rates. -/
def ConstructionFamilies (p : Parameters I K) : Prop :=
  p.AIConstructionFamily ∨ p.AIIConstructionFamily ∨ p.BConstructionFamily ∨
    p.CConstructionFamily ∨ p.DConstructionFamily

private theorem construction_A_or_AII [Fintype I] [CharZero K] (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (hthree : p.ThreeActive) :
    p.AIConstructionFamily ∨ p.AIIConstructionFamily := by
  obtain ⟨a, b, c, hab, hbc⟩ := hthree
  have hactive : ∃ i, p.x i ≠ 0 := ⟨a.val, a.property⟩
  rcases p.activeCore_pureA hf hd hab hbc with hAI | ⟨potential, _, hAII⟩
  · left
    refine ⟨⟨a, b, c, hab, hbc⟩, hAI, fun C hne => ?_⟩
    by_cases hT : p.IsOneWayBlock C
    · left
      apply p.oneWayFamily_of_diamond hd hT hne hactive
      intro i j hij hi hj
      obtain ⟨g, _, rates⟩ := hAI
      obtain ⟨hij', hji'⟩ := rates ⟨i, hi⟩ ⟨j, hj⟩ hij
      change p.g i j = g at hij'
      change p.g j i = g at hji'
      rw [hij', hji', sub_self, sub_self]
    · right
      refine ⟨hT, fun s hs => p.ai_S_component_mixed_rate hf hd hAI ?_ hT hs.1 hs.2⟩
      intro j _
      by_cases ha : a.val = j
      · exact ⟨b.val, fun hb => hab.ne (Subtype.ext (ha.trans hb.symm)), b.property⟩
      · exact ⟨a.val, ha, a.property⟩
  · right
    classical
    let extend (i : I) : K := if hi : p.x i ≠ 0 then potential ⟨i, hi⟩ else 0
    have rates (i j : I) (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
        p.g i j = extend i - extend j ∧ p.g j i = 0 := by
      exact (show p.g i j = potential ⟨i, hi⟩ - potential ⟨j, hj⟩ ∧ p.g j i = 0 from
        hAII ⟨i, hi⟩ ⟨j, hj⟩ hij) |> fun h => by simpa only [extend, dite_eq_left hi, dite_eq_left hj] using h
    refine ⟨⟨a, b, c, hab, hbc⟩, extend, rates, fun C hne => ?_⟩
    have hT : p.IsOneWayBlock C := by
      intro t ht _ i hi
      exact p.aII_mixedReverse_zero hf hd ht a.property b.property c.property hab hbc
        (fun u v huv hu hv => (rates u v huv hu hv).2) i hi
    apply p.oneWayFamily_of_diamond hd hT hne hactive extend
    intro i j hij hi hj
    obtain ⟨hij', hji'⟩ := rates i j hij hi hj
    rw [hij', hji', sub_zero]

private theorem construction_B [Fintype I] (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) {i j : I}
    (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (hsupport : ∀ k, p.x k ≠ 0 → k = i ∨ k = j) : p.BConstructionFamily := by
  classical
  obtain ⟨potential, hpotential⟩ := p.b_exists_activeDifference_potential hij hsupport
  refine ⟨i, j, hij, hi, hj, hsupport, potential, (hpotential i j hij hi hj).symm, fun C hne => ?_⟩
  by_cases hT : p.IsOneWayBlock C
  · exact Or.inl (p.oneWayFamily_of_diamond hd hT hne ⟨i, hi⟩ potential hpotential)
  · right
    refine ⟨hT, ?_⟩
    have hseed := hT
    unfold IsOneWayBlock at hseed
    push Not at hseed
    obtain ⟨r, hr, hC, k, hk, hrev⟩ := hseed
    have hpair : p.mixedReverse r i ≠ 0 ∨ p.mixedReverse r j ≠ 0 := by
      rcases hsupport k hk with rfl | rfl
      · exact Or.inl hrev
      · exact Or.inr hrev
    intro a ha
    exact p.b_sBlock_mixed_rates hf hd hi hj hij hr ha.1 (hC.trans ha.2.symm) hpair

private theorem support_two_of_not_three (p : Parameters I K)
    (hthree : ¬ p.ThreeActive) {i j : I}
    (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
    ∀ k, p.x k ≠ 0 → k = i ∨ k = j := by
  intro k hk
  by_contra h
  push Not at h
  apply hthree
  rcases lt_or_gt_of_ne h.1 with hki | hik
  · exact ⟨⟨k, hk⟩, ⟨i, hi⟩, ⟨j, hj⟩, hki, hij⟩
  · rcases lt_or_gt_of_ne h.2 with hkj | hjk
    · exact ⟨⟨i, hi⟩, ⟨k, hk⟩, ⟨j, hj⟩, hik, hkj⟩
    · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, hij, hjk⟩

/-- Exhaustiveness of the five rate families in Theorem 3.5. -/
theorem constructionFamilies_of_diamond [Fintype I] [CharZero K] (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) : p.ConstructionFamilies := by
  classical
  by_cases hthree : p.ThreeActive
  · rcases p.construction_A_or_AII hf hd hthree with hAI | hAII
    · exact Or.inl hAI
    · exact Or.inr (Or.inl hAII)
  · right
    right
    by_cases hactive : ∃ i, p.x i ≠ 0
    · obtain ⟨i, hi⟩ := hactive
      by_cases hsecond : ∃ j, j ≠ i ∧ p.x j ≠ 0
      · obtain ⟨j, hji, hj⟩ := hsecond
        left
        rcases lt_or_gt_of_ne hji.symm with hij | hji'
        · exact p.construction_B hf hd hij hi hj (p.support_two_of_not_three hthree hij hi hj)
        · exact p.construction_B hf hd hji' hj hi (p.support_two_of_not_three hthree hji' hj hi)
      · right
        left
        refine ⟨i, hi, fun j hj => ?_, fun C => ⟨p.componentOffset hd hi C, ?_⟩⟩
        · by_contra hne
          exact hsecond ⟨j, hne, hj⟩
        · intro a ha
          rw [← ha.2]
          exact (p.componentOffset_component hd hi a).symm
    · exact Or.inr (Or.inr fun i => not_ne_iff.mp (fun hi => hactive ⟨i, hi⟩))

private theorem oneWay_twoActiveRates (p : Parameters I K)
    {C : p.InactiveComponent} {φ : I → K} (h : p.OneWayFamily C φ)
    {i j a : I} (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (ha : p.InactiveMember C a) (hdiff : φ i - φ j = p.g i j - p.g j i) :
    p.TwoActiveRates i j a :=
  Or.inr ⟨h.1 a ha.1 ha.2 i hi, h.1 a ha.1 ha.2 j hj, fun hout =>
    (h.mixedDifference_sub_eq_of_outside ha.1 ha.2 hi hj hij hout).trans hdiff⟩

private theorem component_eq_of_reverse (p : Parameters I K) (hf : p.ForwardNonzero)
    {a b : I} (hab : a < b) (ha : p.x a = 0) (hb : p.x b = 0) (hr : p.g b a ≠ 0) :
    p.inactiveComponent a = p.inactiveComponent b := by
  exact p.inactiveComponent_eq_iff.mpr
    (Relation.ReflTransGen.single ⟨ha, hb, hab.ne, hf a b hab, hr⟩)

/-- The families in (31)–(35) satisfy the diamond equations. -/
theorem diamond_of_constructionFamilies (p : Parameters I K) (hf : p.ForwardNonzero)
    (h : p.ConstructionFamilies) : p.Diamond := by
  rcases h with hAI | hAII | hB | hC | hD
  · obtain ⟨_, ⟨g, _, rates⟩, blocks⟩ := hAI
    have hr (i j : I) (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
        p.g i j = g ∧ p.g j i = g := rates ⟨i, hi⟩ ⟨j, hj⟩ hij
    apply p.diamond_of_rate_cases hf
    · intro a b c hab hbc ha hb hc
      have ab := hr a b hab ha hb
      have ac := hr a c (lt_trans hab hbc) ha hc
      have bc := hr b c hbc hb hc
      exact Or.inl ⟨ac.1.trans ab.1.symm, bc.1.trans ab.1.symm,
        ab.2.trans ab.1.symm, ac.2.trans ab.1.symm, bc.2.trans ab.1.symm⟩
    · intro i j hij hi hj a ha
      have hr := hr i j hij hi hj
      rcases blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩ with hT | ⟨_, hS⟩
      · apply p.oneWay_twoActiveRates hT hij hi hj ⟨ha, rfl⟩
        simp only [hr.1, hr.2, sub_self]
      · obtain ⟨rate, _, hrates⟩ := hS a ⟨ha, rfl⟩
        have hia := hrates i hi
        have hja := hrates j hj
        exact Or.inl ⟨hia.1.trans hja.2.symm, hia.2.trans hja.1.symm,
          by simp only [mixedDifference, hia.1, hia.2, hr.1, hr.2, sub_self]⟩
    · intro i hi a b hab ha hb hr
      have heq := p.component_eq_of_reverse hf hab ha hb hr
      rcases blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩ with hT | ⟨_, hS⟩
      · exact hT.mixedDifference_eq ha hb rfl heq.symm hi
      · obtain ⟨_, _, rA⟩ := hS a ⟨ha, rfl⟩
        obtain ⟨_, _, rB⟩ := hS b ⟨hb, heq.symm⟩
        have hA := rA i hi
        have hB := rB i hi
        simp only [mixedDifference, hA.1, hA.2, hB.1, hB.2, sub_self]
  · obtain ⟨_, φ, rates, blocks⟩ := hAII
    apply p.diamond_of_rate_cases hf
    · intro a b c hab hbc ha hb hc
      have ab := rates a b hab ha hb
      have ac := rates a c (lt_trans hab hbc) ha hc
      have bc := rates b c hbc hb hc
      refine Or.inr ⟨ab.2, ac.2, bc.2, ?_⟩
      change p.g a c = p.g a b + p.g b c
      rw [ab.1, ac.1, bc.1]
      ring
    · intro i j hij hi hj a ha
      apply p.oneWay_twoActiveRates (blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩)
        hij hi hj ⟨ha, rfl⟩
      have hr := rates i j hij hi hj
      rw [hr.1, hr.2, sub_zero]
    · intro i hi a b hab ha hb hr
      have heq := p.component_eq_of_reverse hf hab ha hb hr
      exact (blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩).mixedDifference_eq ha hb rfl heq.symm hi
  · obtain ⟨i, j, hij, _, _, support, φ, hφ, blocks⟩ := hB
    apply p.diamond_of_rate_cases hf
    · intro a b c hab hbc ha hb hc
      rcases support a ha with h | h <;> simp only [h] at hab <;>
        rcases support b hb with h | h <;> simp only [h] at hab hbc <;>
        rcases support c hc with h | h <;> simp only [h] at hbc <;> exfalso <;> order
    · intro ir jr hir hirx hjrx a ha
      have hi : ir = i := by
        rcases support ir hirx with h | h
        · exact h
        · rcases support jr hjrx with h' | h' <;> exfalso <;> order
      have hj : jr = j := by
        rcases support jr hjrx with h | h
        · exfalso
          order
        · exact h
      subst ir
      subst jr
      rcases blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩ with hT | ⟨_, hS⟩
      · exact p.oneWay_twoActiveRates hT hir hirx hjrx ⟨ha, rfl⟩ hφ
      · obtain ⟨h₁, h₂, h₃, _⟩ := hS a ⟨ha, rfl⟩
        exact Or.inl ⟨h₁, h₂, h₃⟩
    · intro k hk a b hab ha hb hr
      have heq := p.component_eq_of_reverse hf hab ha hb hr
      rcases blocks (p.inactiveComponent a) ⟨a, ha, rfl⟩ with hT | ⟨_, hS⟩
      · exact hT.mixedDifference_eq ha hb rfl heq.symm hk
      · obtain ⟨_, _, hAi, hAj⟩ := hS a ⟨ha, rfl⟩
        obtain ⟨_, _, hBi, hBj⟩ := hS b ⟨hb, heq.symm⟩
        rcases support k hk with rfl | rfl
        · exact hAi.trans hBi.symm
        · exact hAj.trans hBj.symm
  · obtain ⟨i, _, support, offsets⟩ := hC
    apply p.diamond_of_rate_cases hf
    · intro a b c hab _ ha hb _
      exact (hab.ne ((support a ha).trans (support b hb).symm)).elim
    · intro a b hab ha hb _ _
      exact (hab.ne ((support a ha).trans (support b hb).symm)).elim
    · intro k hk a b hab ha hb hr
      obtain rfl := support k hk
      have heq := p.component_eq_of_reverse hf hab ha hb hr
      obtain ⟨_, h⟩ := offsets (p.inactiveComponent a)
      exact (h a ⟨ha, rfl⟩).trans (h b ⟨hb, heq.symm⟩).symm
  · intro a b c _ _
    exact (p.triangle a b c).diamond_of_typeD (hD a) (hD b) (hD c)

/-- Theorem 3.5 in signed-rate coordinates. Nonzero forward rates are
assumed throughout, as in the definition of a diffusion algebra. -/
theorem diamond_iff_constructionFamilies [Fintype I] [CharZero K] (p : Parameters I K)
    (hf : p.ForwardNonzero) : p.Diamond ↔ p.ConstructionFamilies :=
  ⟨p.constructionFamilies_of_diamond hf, p.diamond_of_constructionFamilies hf⟩

/-- Equations (31)–(35) classify the tables whose actual presented algebras
have the ordered PBW basis. -/
theorem orderedWords_linearIndependent_iff_constructionFamilies {n : Nat} [CharZero K]
    (p : Parameters (Fin n) K) (hf : p.ForwardNonzero) :
    LinearIndependent K p.orderedWord ↔ p.ConstructionFamilies :=
  (p.orderedWords_linearIndependent_iff_diamond hf).trans (p.diamond_iff_constructionFamilies hf)

/-- Every canonical block restriction of a diffusion table is itself
classified by the same five families. -/
theorem canonical_restriction_constructionFamilies [Finite I] [CharZero K]
    (p : Parameters I K) (hf : p.ForwardNonzero) (hd : p.Diamond)
    (C : p.InactiveComponent) :
    (p.blockRestriction p.inactiveComponent C).ConstructionFamilies := by
  classical
  let _ : Fintype {i // p.blockAlphabet p.inactiveComponent C i} := Fintype.ofFinite _
  exact (p.blockRestriction p.inactiveComponent C).constructionFamilies_of_diamond
    (p.blockRestriction_forwardNonzero p.inactiveComponent C hf)
    ((p.diamond_iff_inactiveComponent_restrictions hf).mp hd C)

/-- The construction and reconstruction in Theorems 3.5 and 3.6 for
an algebra with its actual ordered PBW basis. -/
theorem construction_and_blending_of_pbw {n : Nat} [CharZero K]
    (p : Parameters (Fin n) K) (hf : p.ForwardNonzero)
    (hi : LinearIndependent K p.orderedWord) :
    p.ConstructionFamilies ∧
      (∀ C, (p.blockRestriction p.inactiveComponent C).ConstructionFamilies) ∧
      (∀ C (a b : {i // p.blockAlphabet p.inactiveComponent C i}),
        (p.blockRestriction p.inactiveComponent C).x a = 0 →
        (p.blockRestriction p.inactiveComponent C).x b = 0 →
        (p.blockRestriction p.inactiveComponent C).inactiveComponent a =
          (p.blockRestriction p.inactiveComponent C).inactiveComponent b) ∧
      blendBlocks p.x p.inactiveComponent (fun C => (p.blockRestriction p.inactiveComponent C).g)
        p.g = p := by
  have hd := (p.orderedWords_linearIndependent_iff_diamond hf).mp hi
  exact ⟨p.constructionFamilies_of_diamond hf hd,
    p.canonical_restriction_constructionFamilies hf hd, p.canonicalBlock_inactiveComponent_eq,
    p.blendBlocks_inactiveComponent hf⟩

end DiffusionAlgebras.Parameters
