module

public import DiffusionAlgebras.AppendixMore
public import DiffusionAlgebras.ClassificationSufficiency
public import DiffusionAlgebras.DiamondPBW
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Four generators with two active coefficients

A rate-table criterion for every placement of the active pair in the
fixed PBW order. The two inactive generators each attach to the common
active pair by a three-generator B relation. If the inactive reverse
rate is nonzero, the rate differences of the attachments must agree.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {K : Type*} [Field K]

/-- The two inactive vertices each form a B attachment to the active pair
`i < j`; the inactive reverse rate, if nonzero, couples their offsets. -/
def TwoActiveFourRates (p : Parameters (Fin 4) K) (i j a b : Fin 4) : Prop :=
  p.TwoActiveRates i j a ∧ p.TwoActiveRates i j b ∧
    (p.g b a = 0 ∨
      (p.mixedDifference i a = p.mixedDifference i b ∧
        p.mixedDifference j a = p.mixedDifference j b))

/-- A single inactive generator attaches by a reciprocal B(1) parameter or
by two signed one-way parameters. -/
inductive BAttachment (K : Type*) where
  | reciprocal (rate : K)
  | oneWay (leftDifference rightDifference : K)

/-- Ordered rates from an active source to an inactive index and back, for
a one-way edge with given signed difference. -/
def oneWayRatePair (i a : Fin 4) (offset : K) : K × K :=
  if i < a then (offset, 0) else (0, -offset)

/-- Exact reconstruction of the four raw rates of one mixed attachment.
The B(1) parameter is uniform across the two active indices. In a one-way
attachment the outer positions impose the single difference constraint. -/
def BAttachment.Fits (attachment : BAttachment K) (p : Parameters (Fin 4) K)
    (i j a : Fin 4) : Prop :=
  let delta := p.g i j - p.g j i
  match attachment with
  | .reciprocal r =>
      (p.g i a, p.g a i) = (r, r - delta) ∧ (p.g j a, p.g a j) = (r - delta, r)
  | .oneWay u v =>
      (p.g i a, p.g a i) = oneWayRatePair i a u ∧
      (p.g j a, p.g a j) = oneWayRatePair j a v ∧ (a < i ∨ j < a → u - v = delta)

private theorem pair_eq_oneWayRatePair (p : Parameters (Fin 4) K) (i a : Fin 4) (u : K) :
    (p.g i a, p.g a i) = oneWayRatePair i a u ↔
      p.mixedReverse a i = 0 ∧ p.mixedDifference i a = u := by
  by_cases h : i < a
  · simp only [oneWayRatePair, mixedReverse, mixedDifference, ite_eq_left h, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hr⟩
      exact ⟨hr, by rw [hr, sub_zero]⟩
    · rintro ⟨hr, hu⟩
      exact ⟨by simpa only [hr, sub_zero] using hu, hr⟩
  · simp only [oneWayRatePair, mixedReverse, mixedDifference, ite_eq_right h, Prod.mk.injEq]
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨hr, by rw [hr, hs, zero_sub, neg_neg]⟩
    · rintro ⟨hr, hu⟩
      exact ⟨hr, by rw [hr, zero_sub] at hu; rw [← hu, neg_neg]⟩

/-- The local B condition is exactly the displayed parameterized lists
of rates, including the one-way middle case with independent parameters. -/
theorem twoActiveRates_iff_exists_attachment (p : Parameters (Fin 4) K) (i j a : Fin 4) :
    p.TwoActiveRates i j a ↔ ∃ attachment : BAttachment K, attachment.Fits p i j a := by
  constructor
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · refine ⟨.reciprocal (p.g i a), ?_⟩
      have hm : p.g a i = p.g i a - (p.g i j - p.g j i) := by
        unfold mixedDifference at h₃
        linear_combination -h₃
      simp only [BAttachment.Fits, Prod.mk.injEq, true_and]
      exact ⟨hm, h₂.symm.trans hm, h₁.symm⟩
    · refine ⟨.oneWay (p.mixedDifference i a) (p.mixedDifference j a), ?_⟩
      exact ⟨(pair_eq_oneWayRatePair p i a _).mpr ⟨h₁, rfl⟩,
        (pair_eq_oneWayRatePair p j a _).mpr ⟨h₂, rfl⟩, h₃⟩
  · rintro ⟨attachment, h⟩
    cases attachment with
    | reciprocal r =>
      simp only [BAttachment.Fits, Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.1.trans h.2.2.symm, h.1.2.trans h.2.1.symm,
        by rw [mixedDifference, h.1.1, h.1.2, sub_sub_cancel]⟩
    | oneWay u v =>
      rcases h with ⟨h₁, h₂, ho⟩
      obtain ⟨hz₁, hu⟩ := (pair_eq_oneWayRatePair p i a u).mp h₁
      obtain ⟨hz₂, hv⟩ := (pair_eq_oneWayRatePair p j a v).mp h₂
      exact Or.inr ⟨hz₁, hz₂, by simpa only [hu, hv] using ho⟩

private theorem cover_four {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (k : Fin 4) :
    k = i ∨ k = j ∨ k = a ∨ k = b := by
  let s : Finset (Fin 4) := {i, j, a, b}
  have hcard : s.card = 4 := by
    simp [s, Finset.card_insert_of_notMem, hij.ne, hab.ne, hia, hib, hja, hjb]
  have hu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
  have hk : k ∈ s := hu ▸ Finset.mem_univ k
  simpa only [s, Finset.mem_insert, Finset.mem_singleton] using hk

/-- Under nonzero forward rates, the displayed conditions on the two B
attachments and the inactive reverse rate are necessary and sufficient.
No ordering of the active pair relative to the inactive pair is assumed. -/
theorem diamond_iff_twoActiveFourRates (p : Parameters (Fin 4) K) (hf : p.ForwardNonzero)
    {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (ha : p.x a = 0) (hb : p.x b = 0) :
    p.Diamond ↔ p.TwoActiveFourRates i j a b := by
  constructor
  · intro hd
    refine ⟨p.twoActiveRates_of_diamond hf hd hij hi hj ha,
      p.twoActiveRates_of_diamond hf hd hij hi hj hb, ?_⟩
    by_cases hg : p.g b a = 0
    · exact Or.inl hg
    · have edge : p.InactiveEdge a b := ⟨ha, hb, hab.ne, hf a b hab, hg⟩
      exact Or.inr ⟨p.mixedDifference_eq_of_inactiveEdge hd hi edge,
        p.mixedDifference_eq_of_inactiveEdge hd hj edge⟩
  · rintro ⟨hA, hB, hcross⟩
    have covers := cover_four hij hab (fun h => hi (h ▸ ha)) (fun h => hi (h ▸ hb))
      (fun h => hj (h ▸ ha)) (fun h => hj (h ▸ hb))
    have active (k : Fin 4) (hk : p.x k ≠ 0) : k = i ∨ k = j := by
      rcases covers k with h | h | rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (hk ha).elim
      · exact (hk hb).elim
    have inactive (k : Fin 4) (hk : p.x k = 0) : k = a ∨ k = b := by
      rcases covers k with rfl | rfl | h | h
      · exact (hi hk).elim
      · exact (hj hk).elim
      · exact Or.inl h
      · exact Or.inr h
    apply p.diamond_of_rate_cases hf
    · intro u v w huv hvw hu hv hw
      rcases active u hu with rfl | rfl <;> rcases active v hv with rfl | rfl <;>
        rcases active w hw with rfl | rfl <;> exfalso <;> omega
    · intro l r hlr hl hr z hz
      rcases active l hl with rfl | rfl <;> rcases active r hr with rfl | rfl
      · exact (lt_irrefl _ hlr).elim
      · rcases inactive z hz with rfl | rfl
        · exact hA
        · exact hB
      · exact (lt_asymm hij hlr).elim
      · exact (lt_irrefl _ hlr).elim
    · intro k hk u v huv hu hv hg
      rcases inactive u hu with rfl | rfl <;> rcases inactive v hv with rfl | rfl
      · exact (lt_irrefl _ huv).elim
      · obtain ⟨hci, hcj⟩ := hcross.resolve_left hg
        rcases active k hk with rfl | rfl
        · exact hci
        · exact hcj
      · exact (lt_asymm hab huv).elim
      · exact (lt_irrefl _ huv).elim

/-- Exactly two sources admit the two ordered active and two ordered
inactive positions used in the rate-table criterion. -/
theorem exists_two_inactive_fin_four (p : Parameters (Fin 4) K) {i j : Fin 4}
    (hij : i < j) (support : ∀ k, p.x k ≠ 0 → k = i ∨ k = j) :
    ∃ a b : Fin 4, a < b ∧ p.x a = 0 ∧ p.x b = 0 := by
  classical
  let active : Finset (Fin 4) := {i, j}
  let inactive := Finset.univ \ active
  have ha : active.card = 2 := by simp [active, Finset.card_insert_of_notMem, hij.ne]
  have hcard : inactive.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ active), Finset.card_univ,
      Fintype.card_fin, ha]
  obtain ⟨a, b, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hx (k : Fin 4) (hk : k ∈ inactive) : p.x k = 0 := by
    by_contra hn
    rcases support k hn with rfl | rfl <;> simp [inactive, active] at hk
  have hxa := hx a (by simp [hset])
  have hxb := hx b (by simp [hset])
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨a, b, hab, hxa, hxb⟩
  · exact ⟨b, a, hba, hxb, hxa⟩

/-- Classification in terms of the PBW monomials for stochastic rates.
Forward rates are strictly positive and reverse rates nonnegative. -/
theorem orderedWords_linearIndependent_iff_twoActiveFourRates [Preorder K]
    (p : Parameters (Fin 4) K) (hs : AppendixB.StochasticRates p)
    {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (ha : p.x a = 0) (hb : p.x b = 0) :
    LinearIndependent K p.orderedWord ↔ p.TwoActiveFourRates i j a b :=
  (p.orderedWords_linearIndependent_iff_diamond hs.forwardNonzero).trans
    (p.diamond_iff_twoActiveFourRates hs.forwardNonzero hij hab hi hj ha hb)

/-- Every exactly two-source table in the stochastic parameter range
is classified by two B attachments and the inactive reverse rate,
irrespective of the positions of its active pair. -/
theorem orderedWords_linearIndependent_iff_twoActiveFour [Preorder K]
    (p : Parameters (Fin 4) K) (hs : AppendixB.StochasticRates p) {i j : Fin 4}
    (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (support : ∀ k, p.x k ≠ 0 → k = i ∨ k = j) :
    LinearIndependent K p.orderedWord ↔
      ∃ a b, a < b ∧ p.x a = 0 ∧ p.x b = 0 ∧ p.TwoActiveFourRates i j a b := by
  constructor
  · intro h
    obtain ⟨a, b, hab, ha, hb⟩ := p.exists_two_inactive_fin_four hij support
    exact ⟨a, b, hab, ha, hb,
      (p.orderedWords_linearIndependent_iff_twoActiveFourRates hs hij hab hi hj ha hb).mp h⟩
  · rintro ⟨a, b, hab, ha, hb, h⟩
    exact (p.orderedWords_linearIndependent_iff_twoActiveFourRates hs hij hab hi hj ha hb).mpr h

/-- The full four-generator two-active classification in raw attachment
parameters. The two local choices can overlap at a degenerate B(1) rate. -/
theorem diamond_iff_twoActiveFour_attachments (p : Parameters (Fin 4) K) (hf : p.ForwardNonzero)
    {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (ha : p.x a = 0) (hb : p.x b = 0) :
    p.Diamond ↔ ∃ left right : BAttachment K, left.Fits p i j a ∧ right.Fits p i j b ∧
      (p.g b a = 0 ∨
        (p.mixedDifference i a = p.mixedDifference i b ∧
          p.mixedDifference j a = p.mixedDifference j b)) := by
  rw [p.diamond_iff_twoActiveFourRates hf hij hab hi hj ha hb]
  simp only [TwoActiveFourRates, twoActiveRates_iff_exists_attachment]
  aesop

section Positivity

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem oneWay_no_separation (p : Parameters (Fin 4) K)
    (hs : AppendixB.StochasticRates p) {a i b : Fin 4} (hai : a < i) (hib : i < b)
    (hza : p.mixedReverse a i = 0) (hzb : p.mixedReverse b i = 0)
    (heq : p.mixedDifference i a = p.mixedDifference i b) : False := by
  have hza' : p.g i a = 0 := by simpa [mixedReverse, not_lt_of_gt hai] using hza
  have hzb' : p.g b i = 0 := by simpa [mixedReverse, hib] using hzb
  have hneg : p.mixedDifference i a < 0 := by
    rw [mixedDifference, hza', zero_sub, neg_neg_iff_pos]
    exact (hs a i hai).1
  have hpos : 0 < p.mixedDifference i b := by
    rw [mixedDifference, hzb', sub_zero]
    exact (hs i b hib).1
  exact (not_lt_of_gt hpos) (heq ▸ hneg)

/-- If two one-way inactive attachments have a nonzero connecting reverse
rate, their signed parameters agree. Positivity puts both inactive
indices in the same region of the ordered active pair. -/
theorem twoActiveFour_oneWay_joined (p : Parameters (Fin 4) K)
    (hs : AppendixB.StochasticRates p) {i j a b : Fin 4}
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (ha : p.x a = 0) (hb : p.x b = 0)
    (h : p.TwoActiveFourRates i j a b) (hrev : p.g b a ≠ 0)
    {u v u' v' : K} (first : (BAttachment.oneWay u v).Fits p i j a)
    (second : (BAttachment.oneWay u' v').Fits p i j b) :
    (u = u' ∧ v = v') ∧ (b < i ∨ (i < a ∧ b < j) ∨ j < a) := by
  obtain ⟨hI, hJ⟩ := h.2.2.resolve_left hrev
  obtain ⟨hai, hu⟩ := (pair_eq_oneWayRatePair p i a u).mp first.1
  obtain ⟨haj, hv⟩ := (pair_eq_oneWayRatePair p j a v).mp first.2.1
  obtain ⟨hbi, hu'⟩ := (pair_eq_oneWayRatePair p i b u').mp second.1
  obtain ⟨hbj, hv'⟩ := (pair_eq_oneWayRatePair p j b v').mp second.2.1
  refine ⟨⟨hu.symm.trans (hI.trans hu'), hv.symm.trans (hJ.trans hv')⟩, ?_⟩
  have neAI : a ≠ i := fun e => hi (e ▸ ha)
  have neBI : b ≠ i := fun e => hi (e ▸ hb)
  have neAJ : a ≠ j := fun e => hj (e ▸ ha)
  have neBJ : b ≠ j := fun e => hj (e ▸ hb)
  rcases lt_or_gt_of_ne neBI with hbi' | hib'
  · exact Or.inl hbi'
  · have hia : i < a := by
      rcases lt_or_gt_of_ne neAI with hai' | hia
      · exact (oneWay_no_separation p hs hai' hib' hai hbi hI).elim
      · exact hia
    rcases lt_or_gt_of_ne neBJ with hbj' | hjb'
    · exact Or.inr (Or.inl ⟨hia, hbj'⟩)
    · rcases lt_or_gt_of_ne neAJ with haj' | hja
      · exact (oneWay_no_separation p hs haj' hjb' haj hbj hJ).elim
      · exact Or.inr (Or.inr hja)

end Positivity

end DiffusionAlgebras.Parameters
