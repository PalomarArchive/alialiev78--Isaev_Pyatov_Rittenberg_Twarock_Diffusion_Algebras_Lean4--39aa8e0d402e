module

public import DiffusionAlgebras.Diamond
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.LinearCombination

/-!
# The one-source and zero-source families

The construction with one nonzero source includes the single-offset
family in (4.6) and its blends under (4.8). If all sources vanish,
the relations are the homogeneous equations (4.7).
-/

@[expose] public section

namespace DiffusionAlgebras

variable {I K : Type*} [LinearOrder I] [Field K]

/-- The ordered presentation with just one possibly nonzero source `xi`.
`offset a` is the difference between the rates from and to `i`. -/
def cWithOffset (i : I) (xi : K) (offset mixedRate : I → K)
    (inactiveRate : I → I → K) : Parameters I K where
  x a := if a = i then xi else 0
  g a b := if a = i then mixedRate b else
    if b = i then mixedRate a - offset a else inactiveRate a b

/-- Two inactive letters joined by a nonzero reverse rate have the same offset. -/
def CompatibleOffsets (i : I) (offset : I → K) (inactiveRate : I → I → K) : Prop :=
  ∀ a b, a < b → a ≠ i → b ≠ i → inactiveRate b a ≠ 0 → offset a = offset b

theorem cWithOffset_diamond (i : I) (xi : K) (offset mixedRate : I → K)
    (inactiveRate : I → I → K) (h : CompatibleOffsets i offset inactiveRate) :
    (cWithOffset i xi offset mixedRate inactiveRate).Diamond := by
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  rcases eq_or_ne a i with rfl | ha
  · by_cases hz : inactiveRate c b = 0
    · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
        Triangle.lambda12, cWithOffset, hab.ne.symm, hac.ne.symm, hz]
    · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
        Triangle.lambda12, cWithOffset, hab.ne.symm, hac.ne.symm, h b c hbc hab.ne.symm hac.ne.symm hz]
  · rcases eq_or_ne b i with rfl | hb
    · by_cases hz : inactiveRate c a = 0
      · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
          Triangle.lambda12, cWithOffset, ha, hbc.ne.symm, hz]
      · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
          Triangle.lambda12, cWithOffset, ha, hbc.ne.symm, h a c hac ha hbc.ne.symm hz]
    · rcases eq_or_ne c i with rfl | hc
      · by_cases hz : inactiveRate b a = 0
        · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
            Triangle.lambda12, cWithOffset, ha, hb, hz]
        · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
            Triangle.lambda12, cWithOffset, ha, hb, h a b hab ha hb hz]
      · simp [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
          Triangle.lambda12, cWithOffset, ha, hb, hc]

/-- For one genuinely nonzero source, the diamond equations are equivalent
to agreement of the offsets across every nonzero reverse rate. -/
theorem cWithOffset_diamond_iff (i : I) (xi : K) (hxi : xi ≠ 0)
    (offset mixedRate : I → K) (inactiveRate : I → I → K) :
    (cWithOffset i xi offset mixedRate inactiveRate).Diamond ↔
      CompatibleOffsets i offset inactiveRate := by
  refine ⟨?_, cWithOffset_diamond i xi offset mixedRate inactiveRate⟩
  intro diamond a b hab ha hb hr
  rcases lt_or_gt_of_ne ha with hai | hia
  · rcases lt_or_gt_of_ne hb with hbi | hib
    · have h := (diamond a b i hab hbi).2.2.1
      simp [Parameters.triangle, Triangle.lambda02, Triangle.lambda12,
        cWithOffset, ha, hb, hxi, hr] at h
      linear_combination -h
    · have h := (diamond a i b hai hib).2.1
      simp [Parameters.triangle, Triangle.lambda12, Triangle.lambda01,
        cWithOffset, ha, hb, hxi, hr] at h
      linear_combination -h
  · have h := (diamond i a b hia hab).1
    simp [Parameters.triangle, Triangle.lambda02, Triangle.lambda01,
      cWithOffset, ha, hb, hxi, hr] at h
    linear_combination -h

theorem cWithOffset_forwardNonzero (i : I) (xi : K) (offset mixedRate : I → K)
    (inactiveRate : I → I → K)
    (hAfter : ∀ a, i < a → mixedRate a ≠ 0)
    (hBefore : ∀ a, a < i → mixedRate a ≠ offset a)
    (hInactive : ∀ a b, a < b → a ≠ i → b ≠ i → inactiveRate a b ≠ 0) :
    (cWithOffset i xi offset mixedRate inactiveRate).ForwardNonzero := by
  intro a b hab
  rcases eq_or_ne a i with rfl | ha
  · simpa [cWithOffset] using hAfter b hab
  · rcases eq_or_ne b i with rfl | hb
    · simpa [cWithOffset, ha, sub_ne_zero] using hBefore a hab
    · simpa [cWithOffset, ha, hb] using hInactive a b hab ha hb

/-- Every parameter table supported at a single source admits the offset
coordinates. Together with `cWithOffset_diamond_iff` this covers all such tables. -/
theorem Parameters.eq_cWithOffset_of_single_source (p : Parameters I K) (i : I)
    (hx : ∀ a, a ≠ i → p.x a = 0) :
    p = cWithOffset i (p.x i) (fun a => p.g i a - p.g a i) (p.g i) p.g := by
  cases p with
  | mk g x =>
    simp only [cWithOffset, Parameters.mk.injEq]
    constructor
    · funext a b
      by_cases ha : a = i
      · subst a
        simp
      · by_cases hb : b = i
        · subst b
          simp [ha]
        · simp [ha, hb]
    · funext a
      by_cases ha : a = i
      · subst a
        simp
      · simpa [ha] using (show x a = 0 from hx a ha)

theorem Parameters.diamond_iff_single_source (p : Parameters I K) (i : I)
    (hxi : p.x i ≠ 0) (hx : ∀ a, a ≠ i → p.x a = 0) :
    p.Diamond ↔ CompatibleOffsets i (fun a => p.g i a - p.g a i) p.g := by
  calc
    p.Diamond ↔ (cWithOffset i (p.x i) (fun a => p.g i a - p.g a i) (p.g i) p.g).Diamond := by
      rw [← p.eq_cWithOffset_of_single_source i hx]
    _ ↔ _ := cWithOffset_diamond_iff i (p.x i) hxi _ _ _

/-- The family C with the common offset `delta` from (4.6). -/
def cFamily (i : I) (xi delta : K) (mixedRate : I → K)
    (inactiveRate : I → I → K) : Parameters I K :=
  cWithOffset i xi (fun _ => delta) mixedRate inactiveRate

theorem cFamily_diamond (i : I) (xi delta : K) (mixedRate : I → K)
    (inactiveRate : I → I → K) :
    (cFamily i xi delta mixedRate inactiveRate).Diamond :=
  cWithOffset_diamond i xi (fun _ => delta) mixedRate inactiveRate (fun _ _ _ _ _ _ => rfl)

theorem cFamily_forwardNonzero (i : I) (xi delta : K) (mixedRate : I → K)
    (inactiveRate : I → I → K)
    (hAfter : ∀ a, i < a → mixedRate a ≠ 0)
    (hBefore : ∀ a, a < i → mixedRate a ≠ delta)
    (hInactive : ∀ a b, a < b → a ≠ i → b ≠ i → inactiveRate a b ≠ 0) :
    (cFamily i xi delta mixedRate inactiveRate).ForwardNonzero :=
  cWithOffset_forwardNonzero i xi (fun _ => delta) mixedRate inactiveRate hAfter hBefore hInactive

/-- The inactive rates after suppressing the cross-block reverse edges in (4.8). -/
def cBlendedInactiveRates {B : Type*} [DecidableEq B] (block : I → B)
    (rate : I → I → K) (a b : I) : K :=
  if b < a ∧ block a ≠ block b then 0 else rate a b

/-- Blend any collection of type C blocks with the same active generator.
Their offsets may differ. Cross-block reverse rates are zero, as in (4.8). -/
def cBlended {B : Type*} [DecidableEq B] (i : I) (xi : K) (block : I → B)
    (offset : B → K) (mixedRate : I → K) (inactiveRate : I → I → K) : Parameters I K :=
  cWithOffset i xi (offset ∘ block) mixedRate (cBlendedInactiveRates block inactiveRate)

theorem cBlended_diamond {B : Type*} [DecidableEq B] (i : I) (xi : K) (block : I → B)
    (offset : B → K) (mixedRate : I → K) (inactiveRate : I → I → K) :
    (cBlended i xi block offset mixedRate inactiveRate).Diamond := by
  apply cWithOffset_diamond
  intro a b hab _ _ hReverse
  by_cases hBlock : block a = block b
  · exact congrArg offset hBlock
  · exact (hReverse (by simp [cBlendedInactiveRates, hab, Ne.symm hBlock])).elim

theorem cBlended_forwardNonzero {B : Type*} [DecidableEq B] (i : I) (xi : K) (block : I → B)
    (offset : B → K) (mixedRate : I → K) (inactiveRate : I → I → K)
    (hAfter : ∀ a, i < a → mixedRate a ≠ 0)
    (hBefore : ∀ a, a < i → mixedRate a ≠ offset (block a))
    (hInactive : ∀ a b, a < b → a ≠ i → b ≠ i → inactiveRate a b ≠ 0) :
    (cBlended i xi block offset mixedRate inactiveRate).ForwardNonzero := by
  apply cWithOffset_forwardNonzero i xi _ _ _ hAfter hBefore
  intro a b hab ha hb
  simpa [cBlendedInactiveRates, not_lt_of_gt hab] using hInactive a b hab ha hb

/-- Completeness of the blending construction at the level of rate tables
with exactly one nonzero source. Equal offsets give the blocks. -/
theorem Parameters.eq_cBlended_of_single_source [DecidableEq K] (p : Parameters I K) (i : I)
    (hxi : p.x i ≠ 0) (hx : ∀ a, a ≠ i → p.x a = 0) (h : p.Diamond) :
    p = cBlended i (p.x i) (fun a => p.g i a - p.g a i) id (p.g i) p.g := by
  have hCompatible := (p.diamond_iff_single_source i hxi hx).mp h
  conv_lhs => rw [p.eq_cWithOffset_of_single_source i hx]
  simp only [cBlended, cWithOffset, Function.comp_apply, id_eq, Parameters.mk.injEq, and_true]
  funext a b
  by_cases ha : a = i
  · simp [ha]
  · by_cases hb : b = i
    · simp [ha, hb]
    · by_cases hba : b < a
      · by_cases hOffset : p.g i a - p.g a i = p.g i b - p.g b i
        · simp [ha, hb, hOffset, cBlendedInactiveRates]
        · have hZero : p.g a b = 0 := by
            by_contra hNonzero
            exact hOffset (hCompatible b a hba hb ha hNonzero).symm
          simp [ha, hb, hba, hOffset, hZero, cBlendedInactiveRates]
      · simp [ha, hb, hba, cBlendedInactiveRates]

/-- The family D in (4.7), with all sources zero and otherwise arbitrary rates. -/
def dFamily (rate : I → I → K) : Parameters I K := ⟨rate, fun _ => 0⟩

theorem dFamily_diamond (rate : I → I → K) : (dFamily rate).Diamond := by
  intro a b c _ _
  simp [Triangle.Diamond, Parameters.triangle, dFamily]

theorem dFamily_forwardNonzero_iff (rate : I → I → K) :
    (dFamily rate).ForwardNonzero ↔ ∀ a b, a < b → rate a b ≠ 0 := Iff.rfl

omit [LinearOrder I] in
theorem Parameters.eq_dFamily_of_zero_source (p : Parameters I K)
    (hx : ∀ a, p.x a = 0) : p = dFamily p.g := by
  cases p
  simp only [dFamily, Parameters.mk.injEq, true_and]
  exact funext hx

end DiffusionAlgebras
