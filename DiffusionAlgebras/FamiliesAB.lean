module

public import DiffusionAlgebras.ThreeGenerators
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

/-!
# The type A and type B families

The formulas below are (4.1)–(4.5) of Isaev, Pyatov and Rittenberg.
An index is active if its linear coefficient is nonzero. The constructors
assign rates in both directions, with an arbitrary pair of rates between
inactive indices. This module proves the forward-rate and cubic diamond
conditions separately.
-/

@[expose] public section

namespace DiffusionAlgebras

noncomputable section

variable {I K : Type*} [LinearOrder I] [Field K]

/-- Equation (4.1), the commutator extension of the type A-I core.
The parameter `mixedRate a` depends on the inactive index `a`. -/
def aICommuting (x : I → K) (coreRate : K) (mixedRate : I → K)
    (inactiveRate : I → I → K) : Parameters I K where
  x := x
  g a b := by
    classical
    exact if x a = 0 then
      if x b = 0 then inactiveRate a b else mixedRate a
    else if x b = 0 then mixedRate b else coreRate

theorem aICommuting_diamond (x : I → K) (coreRate : K) (mixedRate : I → K)
    (inactiveRate : I → I → K) :
    (aICommuting x coreRate mixedRate inactiveRate).Diamond := by
  classical
  intro a b c hab hbc
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;> by_cases hc : x c = 0 <;>
    simp [-mul_eq_zero, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12, aICommuting, ha, hb, hc]

theorem aICommuting_forwardNonzero (x : I → K) (coreRate : K)
    (mixedRate : I → K) (inactiveRate : I → I → K)
    (hcore : coreRate ≠ 0)
    (hmixed : ∀ a, x a = 0 → mixedRate a ≠ 0)
    (hinactive : ∀ a b, a < b → x a = 0 → x b = 0 → inactiveRate a b ≠ 0) :
    (aICommuting x coreRate mixedRate inactiveRate).ForwardNonzero := by
  classical
  intro a b hab
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp [aICommuting, ha, hb, hcore, hmixed, hinactive, hab]

/-- Extend a core by using only forward rates on mixed pairs. -/
def directedAExtension (x : I → K) (coreRate : I → I → K)
    (plusRate minusRate : I → K) (inactiveRate : I → I → K) :
    Parameters I K where
  x := x
  g a b := by
    classical
    exact if x a = 0 then
      if x b = 0 then inactiveRate a b else if a < b then minusRate b else 0
    else if x b = 0 then (if a < b then plusRate a else 0) else coreRate a b

/-- Equation (4.2), the directed extension of the type A-I core. -/
def aIDirected (x : I → K) (coreRate plusRate minusRate : K)
    (inactiveRate : I → I → K) : Parameters I K :=
  directedAExtension x (fun _ _ => coreRate) (fun _ => plusRate) (fun _ => minusRate)
    inactiveRate

/-- Equation (4.3), the type A-II extension. -/
def aII (x potential : I → K) (plusRate minusRate : K)
    (inactiveRate : I → I → K) : Parameters I K :=
  directedAExtension x (fun a b => if a < b then potential a - potential b else 0)
    (fun a => plusRate + potential a) (fun a => minusRate - potential a) inactiveRate

/-- In (4.2) and (4.3), opposite rates must sum to zero when the order places
an active index between two inactive indices. -/
def AExtensionBalance (x : I → K) (plusRate minusRate : K) : Prop :=
  ∀ a i b, a < i → i < b → x a = 0 → x i ≠ 0 → x b = 0 →
    minusRate = -plusRate

theorem aIDirected_diamond (x : I → K) (coreRate plusRate minusRate : K)
    (inactiveRate : I → I → K) (balance : AExtensionBalance x plusRate minusRate) :
    (aIDirected x coreRate plusRate minusRate inactiveRate).Diamond := by
  classical
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  have hm := balance a b c hab hbc
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;> by_cases hc : x c = 0 <;>
    simp [-mul_eq_zero, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12, aIDirected, directedAExtension,
      ha, hb, hc, hab, hbc, hac, not_lt_of_gt hab, not_lt_of_gt hbc,
      not_lt_of_gt hac, hm]

theorem aIDirected_forwardNonzero (x : I → K) (coreRate plusRate minusRate : K)
    (inactiveRate : I → I → K) (hcore : coreRate ≠ 0)
    (hplus : plusRate ≠ 0) (hminus : minusRate ≠ 0)
    (hinactive : ∀ a b, a < b → x a = 0 → x b = 0 → inactiveRate a b ≠ 0) :
    (aIDirected x coreRate plusRate minusRate inactiveRate).ForwardNonzero := by
  classical
  intro a b hab
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp [aIDirected, directedAExtension, ha, hb, hab, hcore, hplus, hminus, hinactive]

theorem aII_diamond (x potential : I → K) (plusRate minusRate : K)
    (inactiveRate : I → I → K) (balance : AExtensionBalance x plusRate minusRate) :
    (aII x potential plusRate minusRate inactiveRate).Diamond := by
  classical
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  have hm := balance a b c hab hbc
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;> by_cases hc : x c = 0 <;>
    simp [-mul_eq_zero, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12, aII, directedAExtension,
      ha, hb, hc, hab, hbc, hac, not_lt_of_gt hab, not_lt_of_gt hbc,
      not_lt_of_gt hac, hm]; ring

theorem aII_forwardNonzero (x potential : I → K) (plusRate minusRate : K)
    (inactiveRate : I → I → K)
    (hcore : ∀ a b, a < b → x a ≠ 0 → x b ≠ 0 → potential a ≠ potential b)
    (hplus : ∀ a, x a ≠ 0 → plusRate + potential a ≠ 0)
    (hminus : ∀ a, x a ≠ 0 → minusRate - potential a ≠ 0)
    (hinactive : ∀ a b, a < b → x a = 0 → x b = 0 → inactiveRate a b ≠ 0) :
    (aII x potential plusRate minusRate inactiveRate).ForwardNonzero := by
  classical
  intro a b hab
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp [aII, directedAExtension, ha, hb, hab, sub_ne_zero, hcore, hplus, hminus, hinactive]

/-- A linear term supported on the two specified indices. -/
def twoActiveLinearCoefficients (i j : I) (xi xj : K) (a : I) : K :=
  if a = i then xi else if a = j then xj else 0

private theorem indexCases (i j a : I) : a = i ∨ a = j ∨ (a ≠ i ∧ a ≠ j) := by
  by_cases hi : a = i
  · exact Or.inl hi
  · by_cases hj : a = j
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr ⟨hi, hj⟩)

/-- Equation (4.4), with active indices `i < j` and all the inactive indices
lying between them. The positions correspond to `i = 0` and `j = N - 1`
in the paper. -/
def bI (i j : I) (xi xj coreRate delta : K)
    (mixedRate : I → K) (inactiveRate : I → I → K) : Parameters I K where
  x := twoActiveLinearCoefficients i j xi xj
  g a b :=
    if a = i then
      if b = j then coreRate else mixedRate b
    else if a = j then
      if b = i then coreRate - delta else mixedRate b - delta
    else if b = i then mixedRate a - delta
    else if b = j then mixedRate a
    else inactiveRate a b

/-- For (4.4), both active endpoints lie outside all inactive indices. -/
def BInterval (i j : I) : Prop :=
  ∀ a, a ≠ i → a ≠ j → i < a ∧ a < j

private theorem intervalCases (i j a : I) (interval : BInterval i j) :
    a = i ∨ a = j ∨ (a ≠ i ∧ a ≠ j ∧ i < a ∧ a < j) := by
  rcases indexCases i j a with hi | hj | ⟨hi, hj⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr ⟨hi, hj, interval a hi hj⟩)

theorem bI_diamond (i j : I) (hij : i < j) (xi xj coreRate delta : K)
    (mixedRate : I → K) (inactiveRate : I → I → K) (interval : BInterval i j) :
    (bI i j xi xj coreRate delta mixedRate inactiveRate).Diamond := by
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  rcases intervalCases i j a interval with ha | ha | ⟨hai, haj, hia, haj'⟩ <;>
    rcases intervalCases i j b interval with hb | hb | ⟨hbi, hbj, hib, hbj'⟩ <;>
    rcases intervalCases i j c interval with hc | hc | ⟨hci, hcj, hic, hcj'⟩
  all_goals
    first
    | exfalso; order
    | try subst a
      try subst b
      try subst c
      simp [-mul_eq_zero, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
        Triangle.lambda02, Triangle.lambda12, bI, twoActiveLinearCoefficients,
        Ne.symm hij.ne, *]

theorem bI_forwardNonzero (i j : I) (hij : i < j) (xi xj coreRate delta : K)
    (mixedRate : I → K) (inactiveRate : I → I → K) (interval : BInterval i j)
    (hcore : coreRate ≠ 0)
    (hmixed : ∀ a, a ≠ i → a ≠ j → mixedRate a ≠ 0)
    (hinactive : ∀ a b, a < b → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      inactiveRate a b ≠ 0) :
    (bI i j xi xj coreRate delta mixedRate inactiveRate).ForwardNonzero := by
  intro a b hab
  rcases intervalCases i j a interval with ha | ha | ⟨hai, haj, hia, haj'⟩ <;>
    rcases intervalCases i j b interval with hb | hb | ⟨hbi, hbj, hib, hbj'⟩
  all_goals
    first
    | exfalso; order
    | try subst a
      try subst b
      simp [bI, Ne.symm hij.ne, *]

/-- Equation (4.5), in which each inactive index lies left of both active
indices, between them, or right of both. Active–inactive reverse rates vanish. -/
def bII (i j : I) (xi xj coreRate delta plusRate minusRate : K)
    (inactiveRate : I → I → K) : Parameters I K where
  x := twoActiveLinearCoefficients i j xi xj
  g a b :=
    if a < b then
      if a = i then
        if b = j then coreRate else plusRate
      else if a = j then plusRate - delta
      else if b = i then minusRate - delta
      else if b = j then minusRate
      else inactiveRate a b
    else if a = j ∧ b = i then coreRate - delta
    else if a = i ∨ a = j ∨ b = i ∨ b = j then 0
    else inactiveRate a b

/-- Two distinct regions are occupied exactly when an active index separates
two inactive indices. In that case (4.5) requires the sum of the rates to be
the same as the core rate difference. -/
def BExtensionBalance (i j : I) (delta plusRate minusRate : K) : Prop :=
  ∀ a t b, a < t → t < b → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
    (t = i ∨ t = j) → plusRate + minusRate = delta

theorem bII_diamond (i j : I) (hij : i < j)
    (xi xj coreRate delta plusRate minusRate : K) (inactiveRate : I → I → K)
    (balance : BExtensionBalance i j delta plusRate minusRate) :
    (bII i j xi xj coreRate delta plusRate minusRate inactiveRate).Diamond := by
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  have hnab := not_lt_of_gt hab
  have hnbc := not_lt_of_gt hbc
  have hnac := not_lt_of_gt hac
  have hm : a ≠ i → a ≠ j → c ≠ i → c ≠ j → (b = i ∨ b = j) →
      delta = plusRate + minusRate :=
    fun hai haj hci hcj hb => (balance a b c hab hbc hai haj hci hcj hb).symm
  rcases indexCases i j a with ha | ha | ⟨hai, haj⟩ <;>
    rcases indexCases i j b with hb | hb | ⟨hbi, hbj⟩ <;>
    rcases indexCases i j c with hc | hc | ⟨hci, hcj⟩
  all_goals
    first
    | exfalso; order
    | try subst a
      try subst b
      try subst c
      simp [-mul_eq_zero, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
        Triangle.lambda02, Triangle.lambda12, bII, twoActiveLinearCoefficients,
        hij.ne, Ne.symm hij.ne, *]

theorem bII_forwardNonzero (i j : I) (hij : i < j)
    (xi xj coreRate delta plusRate minusRate : K) (inactiveRate : I → I → K)
    (hcore : coreRate ≠ 0)
    (hplus : ∀ a, a ≠ i → a ≠ j → i < a → plusRate ≠ 0)
    (hplusDelta : ∀ a, a ≠ i → a ≠ j → j < a → plusRate ≠ delta)
    (hminus : ∀ a, a ≠ i → a ≠ j → a < j → minusRate ≠ 0)
    (hminusDelta : ∀ a, a ≠ i → a ≠ j → a < i → minusRate ≠ delta)
    (hinactive : ∀ a b, a < b → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      inactiveRate a b ≠ 0) :
    (bII i j xi xj coreRate delta plusRate minusRate inactiveRate).ForwardNonzero := by
  intro a b hab
  rcases indexCases i j a with ha | ha | ⟨hai, haj⟩ <;>
    rcases indexCases i j b with hb | hb | ⟨hbi, hbj⟩
  all_goals
    first
    | exfalso; order
    | try subst a
      try subst b
      simp [bII, Ne.symm hij.ne, sub_ne_zero, *] <;> solve_by_elim

namespace Parameters

/-- The rate in the ordered direction for the pair consisting of `a` and `i`. -/
def mixedForward (p : Parameters I K) (a i : I) : K :=
  if i < a then p.g i a else p.g a i

/-- The reverse rate for the pair consisting of `a` and `i`. -/
def mixedReverse (p : Parameters I K) (a i : I) : K :=
  if i < a then p.g a i else p.g i a

private theorem aII_mixedPair (p : Parameters I K) (hf : p.ForwardNonzero)
    (hd : p.Diamond) {a i j : I} (ha : p.x a = 0) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0)
    (hij : i < j) (hji : p.g j i = 0) :
    (p.mixedReverse a i = 0 ∧ p.mixedReverse a j = 0) ∨
    (p.mixedReverse a i ≠ 0 ∧ p.mixedReverse a j ≠ 0 ∧
      ((j < a ∨ a < i) →
        p.mixedReverse a i = p.mixedForward a j ∧
        p.mixedReverse a j = p.mixedForward a i ∧
        p.mixedForward a i ≠ p.mixedForward a j) ∧
      (i < a → a < j → p.mixedReverse a i = p.mixedReverse a j)) := by
  have hiaNe : i ≠ a := by
    intro e
    exact hi (e.symm ▸ ha)
  have hajNe : a ≠ j := by
    intro e
    exact hj (e ▸ ha)
  by_cases hja : j < a
  · have hia := lt_trans hij hja
    simp only [mixedForward, mixedReverse, ite_eq_left hia, ite_eq_left hja]
    rcases ((p.triangle i j a).diamond_iff_typeB_right_zero (hf.triangle hij hja)
      hi hj ha).mp (hd i j a hij hja) with h | h
    · rcases h with ⟨hri, hrj, hsum⟩
      change p.g a i = p.g j a at hri
      change p.g a j = p.g i a at hrj
      change p.g i j - p.g j i + p.g j a = p.g i a at hsum
      refine Or.inr ⟨hri ▸ hf j a hja, hrj ▸ hf i a hia, ?_, ?_⟩
      · intro _
        refine ⟨hri, hrj, fun e => hf i j hij ?_⟩
        rw [hji, sub_zero, e] at hsum
        exact add_right_cancel (hsum.trans (zero_add _).symm)
      · exact fun _ haj => (lt_asymm hja haj).elim
    · exact Or.inl ⟨h.1, h.2.1⟩
  · by_cases hai : a < i
    · have haj := lt_trans hai hij
      simp only [mixedForward, mixedReverse, ite_eq_right (not_lt_of_gt hai), ite_eq_right hja]
      rcases ((p.triangle a i j).diamond_iff_typeB_left_zero (hf.triangle hai hij)
        ha hi hj).mp (hd a i j hai hij) with h | h
      · rcases h with ⟨hri, hrj, hsum⟩
        change p.g i a = p.g a j at hri
        change p.g j a = p.g a i at hrj
        change p.g i j - p.g j i + p.g a i = p.g a j at hsum
        refine Or.inr ⟨hri ▸ hf a j haj, hrj ▸ hf a i hai, ?_, ?_⟩
        · intro _
          refine ⟨hri, hrj, fun e => hf i j hij ?_⟩
          rw [hji, sub_zero, e] at hsum
          exact add_right_cancel (hsum.trans (zero_add _).symm)
        · exact fun hia _ => (lt_asymm hai hia).elim
      · exact Or.inl ⟨h.1, h.2.1⟩
    · have hia := lt_of_le_of_ne (le_of_not_gt hai) hiaNe
      have haj := lt_of_le_of_ne (le_of_not_gt hja) hajNe
      simp only [mixedForward, mixedReverse, ite_eq_left hia, ite_eq_right hja]
      rcases ((p.triangle i a j).diamond_iff_typeB_middle_zero hi ha hj).mp
        (hd i a j hia haj) with h | h
      · have hr : p.g a i = p.g j a := h.1
        by_cases hz : p.g a i = 0
        · exact Or.inl ⟨hz, hr.symm.trans hz⟩
        · refine Or.inr ⟨hz, hr ▸ hz, ?_, fun _ _ => hr⟩
          rintro (h | h)
          · exact (hja h).elim
          · exact (hai h).elim
      · exact Or.inl ⟨h.1, h.2⟩

private theorem aII_mixedReverse_zero_of_three (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) {a i j k : I}
    (ha : p.x a = 0) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hk : p.x k ≠ 0)
    (hij : i < j) (hjk : j < k)
    (hlower : ∀ u v, u < v → p.x u ≠ 0 → p.x v ≠ 0 → p.g v u = 0) :
    p.mixedReverse a i = 0 := by
  by_contra hRi
  have hik := lt_trans hij hjk
  obtain ⟨_, hRj, sameIJ, splitIJ⟩ := (aII_mixedPair p hf hd ha hi hj hij
    (hlower i j hij hi hj)).resolve_left (fun h => hRi h.1)
  obtain ⟨_, _, sameIK, splitIK⟩ := (aII_mixedPair p hf hd ha hi hk hik
    (hlower i k hik hi hk)).resolve_left (fun h => hRi h.1)
  obtain ⟨_, _, sameJK, splitJK⟩ := (aII_mixedPair p hf hd ha hj hk hjk
    (hlower j k hjk hj hk)).resolve_left (fun h => hRj h.1)
  by_cases hka : k < a
  · have ij := sameIJ (Or.inl (lt_trans hjk hka))
    have ik := sameIK (Or.inl hka)
    exact (sameJK (Or.inl hka)).2.2 (ij.1.symm.trans ik.1)
  · by_cases hai : a < i
    · have ij := sameIJ (Or.inr hai)
      have ik := sameIK (Or.inr hai)
      exact (sameJK (Or.inr (lt_trans hai hij))).2.2 (ij.1.symm.trans ik.1)
    · have hia : i < a := lt_of_le_of_ne (le_of_not_gt hai)
        (fun e => hi (e.symm ▸ ha))
      have hak : a < k := lt_of_le_of_ne (le_of_not_gt hka) (fun e => hk (e ▸ ha))
      by_cases haj : a < j
      · have hEq := (splitIJ hia haj).symm.trans (splitIK hia hak)
        obtain ⟨h1, h2, hne⟩ := sameJK (Or.inr haj)
        exact hne (h2.symm.trans (hEq.symm.trans h1))
      · have hja : j < a := lt_of_le_of_ne (le_of_not_gt haj)
          (fun e => hj (e.symm ▸ ha))
        have hEq := (splitIK hia hak).trans (splitJK hja hak).symm
        obtain ⟨h1, h2, hne⟩ := sameIJ (Or.inl hja)
        exact hne (h2.symm.trans (hEq.symm.trans h1))

/-- With at least three active indices and zero reverse rates on the active
core, all mixed reverse rates are zero. This proves the directed nature of the
extension of the type A-II core in (4.3). -/
theorem aII_mixedReverse_zero (p : Parameters I K) (hf : p.ForwardNonzero)
    (hd : p.Diamond) {a i j k : I} (ha : p.x a = 0)
    (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hk : p.x k ≠ 0)
    (hij : i < j) (hjk : j < k)
    (hlower : ∀ u v, u < v → p.x u ≠ 0 → p.x v ≠ 0 → p.g v u = 0) :
    ∀ b, p.x b ≠ 0 → p.mixedReverse a b = 0 := by
  have hiZero := aII_mixedReverse_zero_of_three p hf hd ha hi hj hk hij hjk hlower
  intro b hb
  rcases lt_trichotomy i b with hib | rfl | hbi
  · rcases aII_mixedPair p hf hd ha hi hb hib (hlower i b hib hi hb) with h | h
    · exact h.2
    · exact (h.1 hiZero).elim
  · exact hiZero
  · rcases aII_mixedPair p hf hd ha hb hi hbi (hlower b i hbi hb hi) with h | h
    · exact h.1
    · exact (h.2.1 hiZero).elim

/-- For a fixed inactive index in an A-II extension, its left-side forward
rates are `plus + potential i` and its right-side rates are
`minus - potential i`. The constants can depend on that inactive index. -/
theorem aII_mixedForward_offsets (p : Parameters I K) (hd : p.Diamond)
    (potential : I → K) (a : I)
    (hforward : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 →
      p.g i j = potential i - potential j)
    (hreverse : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 → p.g j i = 0) :
    ∃ plus minus : K,
      (∀ i, i < a → p.x i ≠ 0 → p.g i a = plus + potential i) ∧
      (∀ i, a < i → p.x i ≠ 0 → p.g a i = minus - potential i) := by
  have leftOrdered {i j : I} (hij : i < j) (hja : j < a)
      (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
      p.g i a - potential i = p.g j a - potential j := by
    have h := (hd i j a hij hja).2.2.2.2.2
    change p.x i * p.x j * (p.g i j - p.g j i + p.g j a - p.g i a) = 0 at h
    have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hj)
    rw [hforward i j hij hi hj, hreverse i j hij hi hj, sub_zero] at h
    linear_combination -h
  have rightOrdered {i j : I} (hai : a < i) (hij : i < j)
      (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
      p.g a i + potential i = p.g a j + potential j := by
    have h := (hd a i j hai hij).2.2.2.1
    change p.x i * p.x j * (p.g i j - p.g j i + p.g a i - p.g a j) = 0 at h
    have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hj)
    rw [hforward i j hij hi hj, hreverse i j hij hi hj, sub_zero] at h
    linear_combination h
  have hplus : ∃ plus : K, ∀ i, i < a → p.x i ≠ 0 → p.g i a = plus + potential i := by
    by_cases existsLeft : ∃ j, j < a ∧ p.x j ≠ 0
    · obtain ⟨j, hja, hj⟩ := existsLeft
      refine ⟨p.g j a - potential j, fun i hia hi => ?_⟩
      have h : p.g i a - potential i = p.g j a - potential j := by
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact leftOrdered hij hja hi hj
        · rfl
        · exact (leftOrdered hji hia hj hi).symm
      linear_combination h
    · exact ⟨0, fun i hi hn => (existsLeft ⟨i, hi, hn⟩).elim⟩
  have hminus : ∃ minus : K, ∀ i, a < i → p.x i ≠ 0 → p.g a i = minus - potential i := by
    by_cases existsRight : ∃ j, a < j ∧ p.x j ≠ 0
    · obtain ⟨j, haj, hj⟩ := existsRight
      refine ⟨p.g a j + potential j, fun i hai hi => ?_⟩
      have h : p.g a i + potential i = p.g a j + potential j := by
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact rightOrdered hai hij hi hj
        · rfl
        · exact (rightOrdered haj hji hj hi).symm
      linear_combination h
    · exact ⟨0, fun i hi hn => (existsRight ⟨i, hi, hn⟩).elim⟩
  obtain ⟨plus, hplus⟩ := hplus
  obtain ⟨minus, hminus⟩ := hminus
  exact ⟨plus, minus, hplus, hminus⟩

/-- The side-dependent A-II offset, with the right-side rate negated.
This removes the active potential and allows the two sides to be compared. -/
def aIINormalizedMixedRate (p : Parameters I K) (potential : I → K) (a i : I) : K :=
  (if i < a then p.g i a else -p.g a i) - potential i

/-- Inactive indices joined by a nonzero reverse rate have identical normalized
mixed rates at every active index. The three cases are (2.5), (2.6), and (2.7). -/
theorem aII_normalizedMixedRate_eq_of_reverseNonzero (p : Parameters I K)
    (hd : p.Diamond) (potential : I → K) {a b i : I}
    (ha : p.x a = 0) (hb : p.x b = 0) (hi : p.x i ≠ 0) (hab : a < b)
    (hback : p.g b a ≠ 0)
    (hrevA : p.mixedReverse a i = 0) (hrevB : p.mixedReverse b i = 0) :
    p.aIINormalizedMixedRate potential a i = p.aIINormalizedMixedRate potential b i := by
  have hiaNe : i ≠ a := fun e => hi (e.symm ▸ ha)
  have hbiNe : b ≠ i := fun e => hi (e ▸ hb)
  by_cases hia : i < a
  · have hib := lt_trans hia hab
    simp only [mixedReverse, ite_eq_left hia] at hrevA
    simp only [mixedReverse, ite_eq_left hib] at hrevB
    have h := (hd i a b hia hab).1
    change p.x i * p.g b a * (p.g i b - p.g b i - (p.g i a - p.g a i)) = 0 at h
    have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hback)
    rw [hrevA, hrevB, sub_zero, sub_zero] at h
    simp only [aIINormalizedMixedRate, ite_eq_left hia, ite_eq_left hib]
    linear_combination -h
  · by_cases hbi : b < i
    · have hai := lt_trans hab hbi
      simp only [mixedReverse, ite_eq_right hia] at hrevA
      simp only [mixedReverse, ite_eq_right (not_lt_of_gt hbi)] at hrevB
      have h := (hd a b i hab hbi).2.2.1
      change p.x i * p.g b a * (p.g a i - p.g i a - (p.g b i - p.g i b)) = 0 at h
      have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hback)
      rw [hrevA, hrevB, sub_zero, sub_zero] at h
      simp only [aIINormalizedMixedRate, ite_eq_right hia, ite_eq_right (not_lt_of_gt hbi)]
      linear_combination -h
    · have hai := lt_of_le_of_ne (le_of_not_gt hia) (Ne.symm hiaNe)
      have hib := lt_of_le_of_ne (le_of_not_gt hbi) (Ne.symm hbiNe)
      simp only [mixedReverse, ite_eq_right hia] at hrevA
      simp only [mixedReverse, ite_eq_left hib] at hrevB
      have h := (hd a i b hai hib).2.1
      change p.x i * p.g b a * (p.g i b - p.g b i + (p.g a i - p.g i a)) = 0 at h
      have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hi hback)
      rw [hrevA, hrevB, sub_zero, sub_zero] at h
      simp only [aIINormalizedMixedRate, ite_eq_right hia, ite_eq_left hib]
      linear_combination -h

end Parameters

end

end DiffusionAlgebras
