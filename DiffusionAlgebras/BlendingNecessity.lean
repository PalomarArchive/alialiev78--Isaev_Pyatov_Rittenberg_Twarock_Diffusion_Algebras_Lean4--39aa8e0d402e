module

public import DiffusionAlgebras.FamiliesAB
public import DiffusionAlgebras.Blending
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Necessary structure of the inactive blocks

The connected components in §3.1 of Pyatov–Twarock are formed by the
nonzero reverse rates between inactive indices. This file derives the
component-wise rate constraints of Lemma 3.4 from the diamond equations.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

/-- The type of labels of the canonical component partition. -/
abbrev InactiveComponent (p : Parameters I K) :=
  Quotient (Relation.EqvGen.setoid p.InactiveEdge)

/-- The signed difference of mixed rates; it is signed with respect to the
active index, regardless of which index is first in the ordering. -/
def mixedDifference (p : Parameters I K) (i a : I) : K :=
  p.g i a - p.g a i

/-- The three possible positions of the active letter in a type-C triple
give the same signed difference identity. -/
private theorem mixedDifference_eq_of_reverse (p : Parameters I K)
    (hd : p.Diamond) {i a b : I} (hi : p.x i ≠ 0)
    (ha : p.x a = 0) (hb : p.x b = 0) (hab : a < b) (hrev : p.g b a ≠ 0) :
    p.mixedDifference i a = p.mixedDifference i b := by
  have hiaNe : i ≠ a := fun e => hi (e ▸ ha)
  have hibNe : i ≠ b := fun e => hi (e ▸ hb)
  rcases lt_or_gt_of_ne hiaNe with hia | hai
  · have h := ((p.triangle i a b).diamond_iff_typeC_left_nonzero
      hi ha hb).mp (hd i a b hia hab)
    exact (h.resolve_left hrev).symm
  · rcases lt_or_gt_of_ne hibNe with hib | hbi
    · have h := ((p.triangle a i b).diamond_iff_typeC_middle_nonzero
        ha hi hb).mp (hd a i b hai hib)
      have heq : (p.g i b - p.g b i) +
          (p.g a i - p.g i a) = 0 := h.resolve_left hrev
      unfold mixedDifference
      linear_combination -heq
    · have h := ((p.triangle a b i).diamond_iff_typeC_right_nonzero
        ha hb hi).mp (hd a b i hab hbi)
      have heq : p.g a i - p.g i a =
          p.g b i - p.g i b := h.resolve_left hrev
      unfold mixedDifference
      linear_combination -heq

theorem mixedDifference_eq_of_inactiveEdge (p : Parameters I K)
    (hd : p.Diamond) {i a b : I} (hi : p.x i ≠ 0) (edge : p.InactiveEdge a b) :
    p.mixedDifference i a = p.mixedDifference i b := by
  rcases edge with ⟨ha, hb, hne, hforward, hreverse⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact p.mixedDifference_eq_of_reverse hd hi ha hb hlt hreverse
  · exact (p.mixedDifference_eq_of_reverse hd hi hb ha hgt hforward).symm

/-- The signed difference is constant on every connected block, including
when the active index lies between two members of that block. -/
theorem mixedDifference_eq_of_component_eq (p : Parameters I K)
    (hd : p.Diamond) {i a b : I} (hi : p.x i ≠ 0)
    (h : p.inactiveComponent a = p.inactiveComponent b) :
    p.mixedDifference i a = p.mixedDifference i b := by
  have hc : Relation.EqvGen p.InactiveEdge a b := Quotient.exact h
  clear h
  induction hc with
  | rel _ _ e => exact p.mixedDifference_eq_of_inactiveEdge hd hi e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Component offsets for an active index. For one active index this is
the family C constant of (30) and (34). -/
def componentOffset (p : Parameters I K) (hd : p.Diamond) {i : I}
    (hi : p.x i ≠ 0) : p.InactiveComponent → K :=
  Quotient.lift (p.mixedDifference i)
    (fun _ _ h => p.mixedDifference_eq_of_component_eq hd hi (Quotient.sound h))

theorem componentOffset_component (p : Parameters I K) (hd : p.Diamond) {i : I}
    (hi : p.x i ≠ 0) (a : I) :
    p.componentOffset hd hi (p.inactiveComponent a) = p.g i a - p.g a i :=
  rfl

/-- A block of type `Tₐ` in (24) has no nonzero reverse rate against
any active index. -/
def IsOneWayBlock (p : Parameters I K) (block : p.InactiveComponent) : Prop :=
  ∀ a : I, p.x a = 0 → p.inactiveComponent a = block →
    ∀ i : I, p.x i ≠ 0 → p.mixedReverse a i = 0

theorem isOneWayBlock_iff_no_mixed_reverse (p : Parameters I K)
    (block : p.InactiveComponent) :
    p.IsOneWayBlock block ↔ ¬ ∃ a i, p.x a = 0 ∧ p.inactiveComponent a = block ∧
      p.x i ≠ 0 ∧ p.mixedReverse a i ≠ 0 := by
  constructor
  · rintro h ⟨a, i, ha, hblock, hi, hreverse⟩
    exact hreverse (h a ha hblock i hi)
  · intro h a ha hblock i hi
    by_contra hreverse
    exact h ⟨a, i, ha, hblock, hi, hreverse⟩

/-- For an A(II) active core every inactive block is of type `T`,
as in Lemma 3.4(3). -/
theorem aII_isOneWayBlock (p : Parameters I K) (hf : p.ForwardNonzero)
    (hd : p.Diamond) {i j k : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (hk : p.x k ≠ 0) (hij : i < j) (hjk : j < k)
    (hreverse : ∀ u v, u < v → p.x u ≠ 0 → p.x v ≠ 0 → p.g v u = 0)
    (block : p.InactiveComponent) : p.IsOneWayBlock block := by
  intro a ha _ u hu
  exact p.aII_mixedReverse_zero hf hd ha hi hj hk hij hjk hreverse u hu

/-- On a one-way block, the forward rates are the signed component
offsets, according to which side of the active index they belong to.
This is the first part of Lemma 3.4(4). -/
theorem oneWayBlock_mixed_rates (p : Parameters I K) (hd : p.Diamond)
    {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    {a : I} (hxa : p.x a = 0) (ha : p.inactiveComponent a = block)
    {i : I} (hi : p.x i ≠ 0) :
    (i < a → p.g i a = p.componentOffset hd hi block ∧ p.g a i = 0) ∧
    (a < i → p.g a i = -p.componentOffset hd hi block ∧ p.g i a = 0) := by
  have h := hT a hxa ha i hi
  have hdiff := p.componentOffset_component hd hi a
  rw [ha] at hdiff
  constructor
  · intro hia
    have hr : p.g a i = 0 := by
      simpa only [mixedReverse, ite_eq_left hia] using h
    rw [hr, sub_zero] at hdiff
    exact ⟨hdiff.symm, hr⟩
  · intro hai
    have hr : p.g i a = 0 := by
      simpa only [mixedReverse, ite_eq_right (not_lt_of_gt hai)] using h
    rw [hr, zero_sub] at hdiff
    exact ⟨by rw [hdiff, neg_neg], hr⟩

/-- Equations (28) and (29) in terms of signed component offsets.
Either witness (to the left of both active indices or to the right of
both) suffices for the identity. -/
theorem componentOffset_sub_eq_of_outside (p : Parameters I K)
    (hd : p.Diamond) {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    {i j : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j)
    {a : I} (hxa : p.x a = 0) (ha : p.inactiveComponent a = block)
    (hout : a < i ∨ j < a) :
    p.componentOffset hd hi block - p.componentOffset hd hj block =
      p.g i j - p.g j i := by
  rcases hout with hai | hja
  · have haj := lt_trans hai hij
    have hleft := (p.oneWayBlock_mixed_rates hd hT hxa ha hi).2 hai
    have hright := (p.oneWayBlock_mixed_rates hd hT hxa ha hj).2 haj
    have h := (hd a i j hai hij).2.2.2.1
    change p.x i * p.x j * (p.g i j - p.g j i + p.g a i - p.g a j) = 0 at h
    have heq := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hj)
    rw [hleft.1, hright.1] at heq
    linear_combination -heq
  · have hia := lt_trans hij hja
    have hleft := (p.oneWayBlock_mixed_rates hd hT hxa ha hi).1 hia
    have hright := (p.oneWayBlock_mixed_rates hd hT hxa ha hj).1 hja
    have h := (hd i j a hij hja).2.2.2.2.2
    change p.x i * p.x j * (p.g i j - p.g j i + p.g j a - p.g i a) = 0 at h
    have heq := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hj)
    rw [hleft.1, hright.1] at heq
    linear_combination -heq

/-- If an intermediate active index separates two members of a one-way
block, its offset connects the offsets on the outer active indices.
The same conclusion as (28)/(29) then holds across the pair. -/
theorem componentOffset_sub_eq_of_split (p : Parameters I K)
    (hd : p.Diamond) {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    {i j k : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hk : p.x k ≠ 0)
    (hik : i < k) (hkj : k < j)
    {a b : I} (hxa : p.x a = 0) (hxb : p.x b = 0)
    (ha : p.inactiveComponent a = block) (hb : p.inactiveComponent b = block)
    (hak : a < k) (hkb : k < b)
    (hadd : p.g i k - p.g k i + (p.g k j - p.g j k) = p.g i j - p.g j i) :
    p.componentOffset hd hi block - p.componentOffset hd hj block =
      p.g i j - p.g j i := by
  have hleft := p.componentOffset_sub_eq_of_outside hd hT hi hk hik hxb hb (Or.inr hkb)
  have hright := p.componentOffset_sub_eq_of_outside hd hT hk hj hkj hxa ha (Or.inl hak)
  linear_combination hleft + hright + hadd

/-- The gap condition (26). An inactive component lies in an internal
gap if it fits strictly between two consecutive active indices. -/
def InInternalActiveGap (p : Parameters I K) (block : p.InactiveComponent) : Prop :=
  ∃ i j, i < j ∧ p.x i ≠ 0 ∧ p.x j ≠ 0 ∧
    (∀ k, i < k → k < j → p.x k = 0) ∧
    ∀ a, p.x a = 0 → p.inactiveComponent a = block → i < a ∧ a < j

theorem inInternalActiveGap_of_enclosed_of_no_separator (p : Parameters I K)
    [Fintype I] {block : p.InactiveComponent}
    (hne : ∃ a, p.x a = 0 ∧ p.inactiveComponent a = block)
    {i j : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (hin : ∀ a, p.x a = 0 → p.inactiveComponent a = block → i < a ∧ a < j)
    (hns : ¬ ∃ k a b, i < k ∧ k < j ∧ p.x k ≠ 0 ∧ p.x a = 0 ∧
      p.inactiveComponent a = block ∧ p.x b = 0 ∧ p.inactiveComponent b = block ∧
      a < k ∧ k < b) :
    p.InInternalActiveGap block := by
  classical
  let left : Finset I := Finset.univ.filter fun k => p.x k ≠ 0 ∧
    ∀ a, p.x a = 0 → p.inactiveComponent a = block → k < a
  let right : Finset I := Finset.univ.filter fun k => p.x k ≠ 0 ∧
    ∀ a, p.x a = 0 → p.inactiveComponent a = block → a < k
  have hi' : i ∈ left := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hi, fun a ha hb => (hin a ha hb).1⟩
  have hj' : j ∈ right := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hj, fun a ha hb => (hin a ha hb).2⟩
  let lo := left.max' ⟨i, hi'⟩
  let hiGap := right.min' ⟨j, hj'⟩
  have hlo := (Finset.mem_filter.mp (left.max'_mem ⟨i, hi'⟩)).2
  have hhi := (Finset.mem_filter.mp (right.min'_mem ⟨j, hj'⟩)).2
  obtain ⟨a, ha, hblock⟩ := hne
  refine ⟨lo, hiGap, lt_trans (hlo.2 a ha hblock) (hhi.2 a ha hblock),
    hlo.1, hhi.1, ?_, fun r hr hc => ⟨hlo.2 r hr hc, hhi.2 r hr hc⟩⟩
  intro k hlk hkh
  by_contra hak
  have hleft : ¬ ∀ b, p.x b = 0 → p.inactiveComponent b = block → k < b := by
    intro h
    have hm : k ∈ left := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak, h⟩
    exact (not_le_of_gt hlk) (Finset.le_max' left k hm)
  have hright : ¬ ∀ b, p.x b = 0 → p.inactiveComponent b = block → b < k := by
    intro h
    have hm : k ∈ right := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak, h⟩
    exact (not_le_of_gt hkh) (Finset.min'_le right k hm)
  obtain ⟨b, hb⟩ := not_forall.mp hleft
  obtain ⟨c, hc⟩ := not_forall.mp hright
  simp only [not_imp] at hb hc
  have hbk : b < k := lt_of_le_of_ne (le_of_not_gt hb.2.2) fun e => hak (e ▸ hb.1)
  have hkc : k < c := lt_of_le_of_ne (le_of_not_gt hc.2.2) fun e => hak (e ▸ hc.1)
  exact hns ⟨k, b, c, lt_of_le_of_lt (Finset.le_max' left i hi') hlk,
    lt_of_lt_of_le hkh (Finset.min'_le right j hj'), hak,
    hb.1, hb.2.1, hc.1, hc.2.1, hbk, hkc⟩

/-- Outside an internal gap the one-way component has one offset after
subtracting the potential of the active index. This is the common rate
parameter of `Tₐ°` in (31)–(33). -/
theorem componentOffset_sub_eq_of_not_internalGap (p : Parameters I K) [Fintype I]
    (hd : p.Diamond) {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    (hne : ∃ a, p.x a = 0 ∧ p.inactiveComponent a = block)
    (hgap : ¬ p.InInternalActiveGap block)
    (potential : I → K)
    (hpotential : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 →
      p.g i j - p.g j i = potential i - potential j)
    {i j : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j) :
    p.componentOffset hd hi block - p.componentOffset hd hj block =
      potential i - potential j := by
  classical
  rw [← hpotential i j hij hi hj]
  by_cases hout : ∃ a, p.x a = 0 ∧ p.inactiveComponent a = block ∧ (a < i ∨ j < a)
  · obtain ⟨a, hxa, ha, h⟩ := hout
    exact p.componentOffset_sub_eq_of_outside hd hT hi hj hij hxa ha h
  by_cases hsplit : ∃ k a b, i < k ∧ k < j ∧ p.x k ≠ 0 ∧ p.x a = 0 ∧
      p.inactiveComponent a = block ∧ p.x b = 0 ∧ p.inactiveComponent b = block ∧
      a < k ∧ k < b
  · obtain ⟨k, a, b, hik, hkj, hk, hxa, ha, hxb, hb, hak, hkb⟩ := hsplit
    apply p.componentOffset_sub_eq_of_split hd hT hi hj hk hik hkj hxa hxb ha hb hak hkb
    rw [hpotential i k hik hi hk, hpotential k j hkj hk hj, hpotential i j hij hi hj]
    linear_combination
  · exfalso
    apply hgap (p.inInternalActiveGap_of_enclosed_of_no_separator hne hi hj ?_ hsplit)
    intro a hxa ha
    have h := not_or.mp (fun h => hout ⟨a, hxa, ha, h⟩)
    exact ⟨lt_of_le_of_ne (le_of_not_gt h.1) (fun e => hi (e ▸ hxa)),
      lt_of_le_of_ne (le_of_not_gt h.2) (fun e => hj (e ▸ hxa))⟩

/-- Both shapes of a one-way component in Theorem 3.5. The offsets of
an internal-gap block can have independent shifts for the two sides.
All offsets of any other block have a common shift. -/
theorem oneWayBlock_offset_profiles (p : Parameters I K) [Fintype I]
    (hd : p.Diamond) {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    (hne : ∃ a, p.x a = 0 ∧ p.inactiveComponent a = block)
    (hactive : ∃ i, p.x i ≠ 0) (potential : I → K)
    (hpotential : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 →
      p.g i j - p.g j i = potential i - potential j) :
    (∃ i j, i < j ∧ p.x i ≠ 0 ∧ p.x j ≠ 0 ∧
      (∀ k, i < k → k < j → p.x k = 0) ∧
      (∀ a, p.x a = 0 → p.inactiveComponent a = block → i < a ∧ a < j) ∧
      ∃ left right : K, ∀ k (hk : p.x k ≠ 0),
        (k ≤ i → p.componentOffset hd hk block = potential k + left) ∧
        (j ≤ k → p.componentOffset hd hk block = potential k + right)) ∨
    (¬ p.InInternalActiveGap block ∧
      ∃ shift : K, ∀ k (hk : p.x k ≠ 0),
        p.componentOffset hd hk block = potential k + shift) := by
  classical
  by_cases hgap : p.InInternalActiveGap block
  · obtain ⟨i, j, hij, hi, hj, hconsecutive, hinside⟩ := hgap
    obtain ⟨a, hxa, ha⟩ := hne
    obtain ⟨hia, haj⟩ := hinside a hxa ha
    refine Or.inl ⟨i, j, hij, hi, hj, hconsecutive, hinside,
      p.componentOffset hd hi block - potential i,
      p.componentOffset hd hj block - potential j, fun k hk => ⟨?_, ?_⟩⟩
    · intro hki
      rcases lt_or_eq_of_le hki with hlt | rfl
      · have h := p.componentOffset_sub_eq_of_outside hd hT hk hi hlt hxa ha (Or.inr hia)
        rw [hpotential k i hlt hk hi] at h
        linear_combination h
      · linear_combination
    · intro hjk
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · have h := p.componentOffset_sub_eq_of_outside hd hT hj hk hlt hxa ha (Or.inl haj)
        rw [hpotential j k hlt hj hk] at h
        linear_combination -h
      · linear_combination
  · obtain ⟨i, hi⟩ := hactive
    refine Or.inr ⟨hgap, p.componentOffset hd hi block - potential i, fun k hk => ?_⟩
    rcases lt_trichotomy k i with hki | rfl | hik
    · have h := p.componentOffset_sub_eq_of_not_internalGap hd hT hne hgap potential
        hpotential hk hi hki
      linear_combination h
    · linear_combination
    · have h := p.componentOffset_sub_eq_of_not_internalGap hd hT hne hgap potential
        hpotential hi hk hik
      linear_combination -h

/-- The one-way component families in (31)–(33), expressed directly by
equations on the mixed rates. The shape condition is independent of the
diamond equations. A gap block has two shifts, one per side, and all
other blocks have a single shift. -/
def OneWayFamily (p : Parameters I K) (block : p.InactiveComponent) (potential : I → K) : Prop :=
  p.IsOneWayBlock block ∧
    ((∃ i j, i < j ∧ p.x i ≠ 0 ∧ p.x j ≠ 0 ∧
      (∀ k, i < k → k < j → p.x k = 0) ∧
      (∀ a, p.x a = 0 → p.inactiveComponent a = block → i < a ∧ a < j) ∧
      ∃ left right : K, ∀ a, p.x a = 0 → p.inactiveComponent a = block →
        ∀ k, p.x k ≠ 0 →
          (k ≤ i → p.mixedDifference k a = potential k + left) ∧
          (j ≤ k → p.mixedDifference k a = potential k + right)) ∨
    (¬ p.InInternalActiveGap block ∧
      ∃ shift : K, ∀ a, p.x a = 0 → p.inactiveComponent a = block →
        ∀ k, p.x k ≠ 0 → p.mixedDifference k a = potential k + shift))

theorem oneWayFamily_of_diamond (p : Parameters I K) [Fintype I] (hd : p.Diamond)
    {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    (hne : ∃ a, p.x a = 0 ∧ p.inactiveComponent a = block)
    (hactive : ∃ i, p.x i ≠ 0) (potential : I → K)
    (hpotential : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 →
      p.g i j - p.g j i = potential i - potential j) :
    p.OneWayFamily block potential := by
  refine ⟨hT, ?_⟩
  rcases p.oneWayBlock_offset_profiles hd hT hne hactive potential hpotential with
    ⟨i, j, hij, hi, hj, hc, hins, left, right, hp⟩ | ⟨hg, shift, hp⟩
  · refine Or.inl ⟨i, j, hij, hi, hj, hc, hins, left, right, ?_⟩
    intro a _ ha k hk
    have hm := p.componentOffset_component hd hk a
    rw [ha] at hm
    exact ⟨fun h => hm.symm.trans ((hp k hk).1 h), fun h => hm.symm.trans ((hp k hk).2 h)⟩
  · refine Or.inr ⟨hg, shift, ?_⟩
    intro a _ ha k hk
    have hm := p.componentOffset_component hd hk a
    rw [ha] at hm
    exact hm.symm.trans (hp k hk)

/-- In either allowed shape the mixed difference at a fixed active index
is constant over the entire inactive component. -/
theorem OneWayFamily.mixedDifference_eq {p : Parameters I K} {block : p.InactiveComponent}
    {potential : I → K} (h : p.OneWayFamily block potential)
    {a b k : I} (hxa : p.x a = 0) (hxb : p.x b = 0)
    (ha : p.inactiveComponent a = block) (hb : p.inactiveComponent b = block)
    (hk : p.x k ≠ 0) :
    p.mixedDifference k a = p.mixedDifference k b := by
  rcases h.2 with ⟨i, j, _, _, _, hc, _, _, _, hp⟩ | ⟨_, _, hp⟩
  · by_cases hki : k ≤ i
    · exact ((hp a hxa ha k hk).1 hki).trans ((hp b hxb hb k hk).1 hki).symm
    · have hjk : j ≤ k := le_of_not_gt fun hkj => hk (hc k (lt_of_not_ge hki) hkj)
      exact ((hp a hxa ha k hk).2 hjk).trans ((hp b hxb hb k hk).2 hjk).symm
  · exact (hp a hxa ha k hk).trans (hp b hxb hb k hk).symm

/-- For an inactive index exterior to two active indices, the offsets of
those active indices differ by their potential difference. -/
theorem OneWayFamily.mixedDifference_sub_eq_of_outside {p : Parameters I K}
    {block : p.InactiveComponent} {potential : I → K} (h : p.OneWayFamily block potential)
    {a i j : I} (hxa : p.x a = 0) (ha : p.inactiveComponent a = block)
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j) (hout : a < i ∨ j < a) :
    p.mixedDifference i a - p.mixedDifference j a = potential i - potential j := by
  rcases h.2 with ⟨l, u, _, _, _, hc, hins, _, _, hp⟩ | ⟨_, _, hp⟩
  · obtain ⟨hla, hau⟩ := hins a hxa ha
    rcases hout with hai | hja
    · have hui : u ≤ i := le_of_not_gt fun hiu => hi (hc i (lt_trans hla hai) hiu)
      have h₁ := (hp a hxa ha i hi).2 hui
      have h₂ := (hp a hxa ha j hj).2 (le_trans hui hij.le)
      linear_combination h₁ - h₂
    · have hjl : j ≤ l := le_of_not_gt fun hlj => hj (hc j hlj (lt_trans hja hau))
      have h₁ := (hp a hxa ha i hi).1 (le_trans hij.le hjl)
      have h₂ := (hp a hxa ha j hj).1 hjl
      linear_combination h₁ - h₂
  · linear_combination hp a hxa ha i hi - hp a hxa ha j hj

/-- A mixed reverse edge to either of two active indices enforces the
type-B(1) table, in each of the three possible positions of the inactive
index. The last two identities use a sign fixed by the active index. -/
theorem twoActive_mixedRates_of_reverseNonzero (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    {i j a : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j)
    (ha : p.x a = 0) (h : p.mixedReverse a i ≠ 0 ∨ p.mixedReverse a j ≠ 0) :
    p.g i a = p.g a j ∧ p.g a i = p.g j a ∧
      p.mixedDifference i a = p.g i j - p.g j i ∧
      p.mixedDifference j a = -(p.g i j - p.g j i) := by
  have hiaNe : i ≠ a := fun e => hi (e ▸ ha)
  have hajNe : a ≠ j := fun e => hj (e ▸ ha)
  have finish (h₁ : p.g i a = p.g a j) (h₂ : p.g a i = p.g j a)
      (h₃ : p.mixedDifference i a = p.g i j - p.g j i) :
      p.g i a = p.g a j ∧ p.g a i = p.g j a ∧
        p.mixedDifference i a = p.g i j - p.g j i ∧
        p.mixedDifference j a = -(p.g i j - p.g j i) := by
    refine ⟨h₁, h₂, h₃, ?_⟩
    unfold mixedDifference at h₃ ⊢
    linear_combination h₁ - h₂ - h₃
  by_cases hja : j < a
  · have hia := lt_trans hij hja
    simp only [mixedReverse, ite_eq_left hia, ite_eq_left hja] at h
    have hb := ((p.triangle i j a).diamond_iff_typeB_right_zero (hf.triangle hij hja)
      hi hj ha).mp (hd i j a hij hja)
    rcases hb with ⟨h₂, h₁, hsum⟩ | ⟨hz₁, hz₂, _⟩
    · change p.g a i = p.g j a at h₂
      change p.g a j = p.g i a at h₁
      change p.g i j - p.g j i + p.g j a = p.g i a at hsum
      apply finish h₁.symm h₂
      unfold mixedDifference
      linear_combination -hsum - h₂
    · exact (h.elim (fun hne => hne hz₁) (fun hne => hne hz₂)).elim
  · by_cases hai : a < i
    · have haj := lt_trans hai hij
      simp only [mixedReverse, ite_eq_right (not_lt_of_gt hai), ite_eq_right hja] at h
      have hb := ((p.triangle a i j).diamond_iff_typeB_left_zero (hf.triangle hai hij)
        ha hi hj).mp (hd a i j hai hij)
      rcases hb with ⟨h₁, h₂, hsum⟩ | ⟨hz₁, hz₂, _⟩
      · change p.g i a = p.g a j at h₁
        change p.g j a = p.g a i at h₂
        change p.g i j - p.g j i + p.g a i = p.g a j at hsum
        apply finish h₁ h₂.symm
        unfold mixedDifference
        linear_combination h₁ - hsum
      · exact (h.elim (fun hne => hne hz₁) (fun hne => hne hz₂)).elim
    · have hia := lt_of_le_of_ne (le_of_not_gt hai) hiaNe
      have haj := lt_of_le_of_ne (le_of_not_gt hja) hajNe
      simp only [mixedReverse, ite_eq_left hia, ite_eq_right hja] at h
      have hb := ((p.triangle i a j).diamond_iff_typeB_middle_zero hi ha hj).mp
        (hd i a j hia haj)
      rcases hb with ⟨h₂, h₁, hsum⟩ | ⟨hz₁, hz₂⟩
      · exact finish h₁ h₂ hsum.symm
      · exact (h.elim (fun hne => hne hz₁) (fun hne => hne hz₂)).elim

/-- Once an inactive component contains a mixed reverse edge, the two
active indices have fixed opposite offsets on its whole component. -/
theorem b_componentOffsets_of_reverseNonzero (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    {i j a : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j)
    (ha : p.x a = 0) (h : p.mixedReverse a i ≠ 0 ∨ p.mixedReverse a j ≠ 0) :
    p.componentOffset hd hi (p.inactiveComponent a) = p.g i j - p.g j i ∧
      p.componentOffset hd hj (p.inactiveComponent a) = -(p.g i j - p.g j i) := by
  exact (p.twoActive_mixedRates_of_reverseNonzero hf hd hi hj hij ha h).2.2

/-- Every member of an `S` component for two active indices has the two
cross equalities and the common difference of (33). A member can have
both mixed reverse rates zero in the degenerate interior case. -/
theorem b_sBlock_mixed_rates (p : Parameters I K) (hf : p.ForwardNonzero)
    (hd : p.Diamond) {i j a b : I} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hij : i < j)
    (ha : p.x a = 0) (hb : p.x b = 0) (hab : p.inactiveComponent a = p.inactiveComponent b)
    (h : p.mixedReverse a i ≠ 0 ∨ p.mixedReverse a j ≠ 0) :
    p.g i b = p.g b j ∧ p.g b i = p.g j b ∧
      p.mixedDifference i b = p.g i j - p.g j i ∧
      p.mixedDifference j b = -(p.g i j - p.g j i) := by
  have hdiff := (p.twoActive_mixedRates_of_reverseNonzero hf hd hi hj hij ha h).2.2
  have hl := (p.mixedDifference_eq_of_component_eq hd hi hab).symm.trans hdiff.1
  have hr := (p.mixedDifference_eq_of_component_eq hd hj hab).symm.trans hdiff.2
  unfold mixedDifference at hl hr
  by_cases hne : p.mixedReverse b i ≠ 0 ∨ p.mixedReverse b j ≠ 0
  · exact p.twoActive_mixedRates_of_reverseNonzero hf hd hi hj hij hb hne
  have hzero := not_or.mp hne
  have hz₁ := not_ne_iff.mp hzero.1
  have hz₂ := not_ne_iff.mp hzero.2
  by_cases hjb : j < b
  · have hib := lt_trans hij hjb
    rw [mixedReverse, ite_eq_left hib] at hz₁
    have hfwd := (hd i j b hij hjb).2.2.2.2.2
    change p.x i * p.x j * (p.g i j - p.g j i + p.g j b - p.g i b) = 0 at hfwd
    have heq := (mul_eq_zero.mp hfwd).resolve_left (mul_ne_zero hi hj)
    exact (hf j b hjb (by linear_combination heq + hl + hz₁)).elim
  · by_cases hbi : b < i
    · have hbj := lt_trans hbi hij
      rw [mixedReverse, ite_eq_right (not_lt_of_gt hbi)] at hz₁
      have hfwd := (hd b i j hbi hij).2.2.2.1
      change p.x i * p.x j * (p.g i j - p.g j i + p.g b i - p.g b j) = 0 at hfwd
      have heq := (mul_eq_zero.mp hfwd).resolve_left (mul_ne_zero hi hj)
      exact (hf b j hbj (by linear_combination -heq - hl + hz₁)).elim
    · have hib : i < b := lt_of_le_of_ne (le_of_not_gt hbi) (fun e => hi (e ▸ hb))
      rw [mixedReverse, ite_eq_left hib] at hz₁
      rw [mixedReverse, ite_eq_right hjb] at hz₂
      refine ⟨?_, hz₁.trans hz₂.symm, hl, hr⟩
      linear_combination hl + hr + hz₁ - hz₂

/-- A two-active core always has potentials for its signed rate difference.
This lets the common one-way block theorem use the same coordinates for
type B as for types A(I) and A(II). -/
theorem b_exists_activeDifference_potential (p : Parameters I K) {i j : I}
    (hij : i < j) (hsupport : ∀ k, p.x k ≠ 0 → k = i ∨ k = j) :
    ∃ potential : I → K, ∀ a b, a < b → p.x a ≠ 0 → p.x b ≠ 0 →
      p.g a b - p.g b a = potential a - potential b := by
  refine ⟨fun a => if a = i then p.g i j - p.g j i else 0, ?_⟩
  intro a b hab ha hb
  rcases hsupport a ha with rfl | rfl <;> rcases hsupport b hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · simp [hij.ne.symm]
  · exact (hij.not_gt hab).elim
  · exact (lt_irrefl _ hab).elim

end DiffusionAlgebras.Parameters
