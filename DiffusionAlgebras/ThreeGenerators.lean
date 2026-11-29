module

public import DiffusionAlgebras.Diamond
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The three-generator classification

The index positions `0`, `1`, and `2` stand for the increasing triple
`α < β < γ`. This module solves the six diamond equations, with the
forward rates nonzero as required by (2.3). The names and numbering of
the families follow §3 of Isaev, Pyatov, and Rittenberg.
-/

@[expose] public section

namespace DiffusionAlgebras.Triangle

variable {K : Type*} [Field K] (t : Triangle K)

/-- The single-rate family (3.5). -/
def TypeAI : Prop :=
  t.g02 = t.g01 ∧ t.g12 = t.g01 ∧ t.g10 = t.g01 ∧ t.g20 = t.g01 ∧ t.g21 = t.g01

/-- The zero reverse rate family (3.6), in rate coordinates. -/
def TypeAII : Prop :=
  t.g10 = 0 ∧ t.g20 = 0 ∧ t.g21 = 0 ∧ t.g02 = t.g01 + t.g12

/-- The family (3.9), with the zero source coefficient at the middle index. -/
def TypeB1MiddleZero : Prop :=
  t.g10 = t.g21 ∧ t.g01 = t.g12 ∧ t.g02 - t.g20 = t.g01 - t.g10

/-- The family (3.10). -/
def TypeB2 : Prop :=
  t.g10 = 0 ∧ t.g21 = 0

/-- The presentation (3.11) of the family B(1). -/
def TypeB1RightZero : Prop :=
  t.g20 = t.g12 ∧ t.g21 = t.g02 ∧ (t.g01 - t.g10) + t.g12 = t.g02

/-- The presentation (3.12) of the family B(1). -/
def TypeB1LeftZero : Prop :=
  t.g10 = t.g02 ∧ t.g20 = t.g01 ∧ (t.g12 - t.g21) + t.g01 = t.g02

/-- The family (3.13). -/
def TypeB3 : Prop :=
  t.g20 = 0 ∧ t.g21 = 0 ∧ (t.g01 - t.g10) + t.g12 = t.g02

/-- The family (3.14). -/
def TypeB4 : Prop :=
  t.g10 = 0 ∧ t.g20 = 0 ∧ (t.g12 - t.g21) + t.g01 = t.g02

/-- The A(II) rates are differences of three distinct potentials. -/
theorem typeAII_iff_potentials (hf : t.ForwardNonzero) :
    t.TypeAII ↔ t.g10 = 0 ∧ t.g20 = 0 ∧ t.g21 = 0 ∧
      ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        t.g01 = a - b ∧ t.g02 = a - c ∧ t.g12 = b - c := by
  rcases hf with ⟨hf01, hf02, hf12⟩
  constructor
  · rintro ⟨h10, h20, h21, hAdd⟩
    have hDiff : t.g01 = t.g02 - t.g12 := by linear_combination -hAdd
    refine ⟨h10, h20, h21, t.g02, t.g12, 0, ?_, hf02, hf12, hDiff, by simp, by simp⟩
    exact sub_ne_zero.mp (hDiff ▸ hf01)
  · rintro ⟨h10, h20, h21, a, b, c, _, _, _, h01, h02, h12⟩
    refine ⟨h10, h20, h21, ?_⟩
    linear_combination h02 - h01 - h12

/-- Case A of §3. The parameters of the paper lie in characteristic zero. -/
theorem diamond_iff_typeA [CharZero K] (hf : t.ForwardNonzero)
    (hx0 : t.x0 ≠ 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 ≠ 0) :
    t.Diamond ↔ t.TypeAI ∨ t.TypeAII := by
  rcases hf with ⟨_, hf02, hf12⟩
  constructor
  · intro h
    simp only [Diamond, lambda01, lambda02, lambda12, mul_eq_zero, hx0, hx1, hx2, false_or, sub_eq_zero] at h
    rcases h with ⟨hfirst, hsecond, hthird, _, hrev, hlast⟩
    by_cases hzero : t.g10 = 0
    · have h21 : t.g21 = 0 := hrev.symm.trans hzero
      have hAdd : t.g02 = t.g01 + t.g12 := by
        linear_combination -hlast - hzero
      have h20 : t.g20 = 0 := by
        rcases hsecond with h20 | hsum
        · exact h20
        · simp only [hzero, h21, sub_zero] at hsum
          exact (hf02 (by linear_combination hAdd + hsum)).elim
      exact Or.inr ⟨hzero, h20, h21, hAdd⟩
    · have hn21 : t.g21 ≠ 0 := hrev ▸ hzero
      have hleft := hfirst.resolve_left hn21
      have hright := hthird.resolve_left hzero
      have h12 : t.g12 = t.g01 := by
        linear_combination hleft - hright - hrev
      have h20 : t.g20 = t.g12 := by
        linear_combination -hleft - hlast
      have hsum := hsecond.resolve_left (h20.symm ▸ hf12)
      have hdouble : (2 : K) * (t.g01 - t.g10) = 0 := by
        linear_combination hsum + hright - hleft
      have htwo : (2 : K) ≠ 0 := OfNat.ofNat_ne_zero 2
      have h10 : t.g10 = t.g01 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hdouble).resolve_left htwo)).symm
      have h02 : t.g02 = t.g01 := by
        linear_combination -hlast + h12 - h10
      exact Or.inl ⟨h02, h12, h10, h20.trans h12, hrev.symm.trans h10⟩
  · rintro (⟨h02, h12, h10, h20, h21⟩ | ⟨h10, h20, h21, hAdd⟩)
    · simp [Diamond, lambda01, lambda02, lambda12, h02, h12, h10, h20, h21]
    · simp [Diamond, lambda01, lambda02, lambda12, h10, h20, h21, hAdd, add_comm]

/-- Case B with the middle source coefficient zero, equations (3.9) and (3.10). -/
theorem diamond_iff_typeB_middle_zero (hx0 : t.x0 ≠ 0) (hx1 : t.x1 = 0)
    (hx2 : t.x2 ≠ 0) : t.Diamond ↔ t.TypeB1MiddleZero ∨ t.TypeB2 := by
  simp only [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero, mul_zero, zero_mul, false_or,
    sub_eq_zero, eq_self, true_and, and_true]
  constructor
  · rintro ⟨hfirst, hthird, hrev⟩
    by_cases h10 : t.g10 = 0
    · exact Or.inr ⟨h10, hrev.symm.trans h10⟩
    · have hleft := hfirst.resolve_left (hrev ▸ h10)
      have hright := hthird.resolve_left h10
      have hforward : t.g01 = t.g12 := by
        linear_combination -hleft + hright + hrev
      exact Or.inl ⟨hrev, hforward, hleft⟩
  · rintro (⟨hrev, hforward, hleft⟩ | ⟨h10, h21⟩)
    · refine ⟨Or.inr hleft, Or.inr ?_, hrev⟩
      linear_combination hleft + hforward - hrev
    · exact ⟨Or.inl h21, Or.inl h10, h10.trans h21.symm⟩

/-- Case B with the last source coefficient zero, equations (3.11) and (3.13). -/
theorem diamond_iff_typeB_right_zero (hf : t.ForwardNonzero)
    (hx0 : t.x0 ≠ 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 = 0) :
    t.Diamond ↔ t.TypeB1RightZero ∨ t.TypeB3 := by
  rcases hf with ⟨_, hf02, hf12⟩
  simp only [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero, mul_zero, zero_mul, false_or,
    sub_eq_zero, eq_self, true_and]
  constructor
  · rintro ⟨hfirst, hsecond, hforward⟩
    by_cases h20 : t.g20 = 0
    · have h21 : t.g21 = 0 := by
        rcases hfirst with h21 | hleft
        · exact h21
        · exact (hf12 (by linear_combination hleft + hforward + h20)).elim
      exact Or.inr ⟨h20, h21, hforward⟩
    · have hsum := hsecond.resolve_left h20
      have h21 : t.g21 = t.g02 := by linear_combination hforward - hsum
      have hleft := hfirst.resolve_left (h21.symm ▸ hf02)
      exact Or.inl ⟨by linear_combination -hleft - hforward, h21, hforward⟩
  · rintro (⟨h20, h21, hforward⟩ | ⟨h20, h21, hforward⟩)
    · refine ⟨Or.inr ?_, Or.inr ?_, hforward⟩
      · linear_combination -hforward - h20
      · linear_combination hforward - h21
    · exact ⟨Or.inl h21, Or.inl h20, hforward⟩

/-- Case B with the first source coefficient zero, equations (3.12) and (3.14). -/
theorem diamond_iff_typeB_left_zero (hf : t.ForwardNonzero)
    (hx0 : t.x0 = 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 ≠ 0) :
    t.Diamond ↔ t.TypeB1LeftZero ∨ t.TypeB4 := by
  rcases hf with ⟨hf01, hf02, _⟩
  simp only [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero, zero_mul, false_or,
    sub_eq_zero, eq_self, true_and, and_true]
  constructor
  · rintro ⟨hsecond, hthird, hforward⟩
    by_cases h20 : t.g20 = 0
    · have h10 : t.g10 = 0 := by
        rcases hthird with h10 | hright
        · exact h10
        · exact (hf01 (by linear_combination hright + hforward + h20)).elim
      exact Or.inr ⟨h10, h20, hforward⟩
    · have hsum := hsecond.resolve_left h20
      have h10 : t.g10 = t.g02 := by linear_combination hforward - hsum
      have hright := hthird.resolve_left (h10.symm ▸ hf02)
      exact Or.inl ⟨h10, by linear_combination -hright - hforward, hforward⟩
  · rintro (⟨h10, h20, hforward⟩ | ⟨h10, h20, hforward⟩)
    · refine ⟨Or.inr ?_, Or.inr ?_, hforward⟩
      · linear_combination hforward - h10
      · linear_combination -hforward - h20
    · exact ⟨Or.inl h20, Or.inl h10, hforward⟩

/-- Equations (3.15) and (3.16), distinguished by the reverse rate
for the pair of generators with zero source coefficients. -/
theorem diamond_iff_typeC_left_nonzero (hx0 : t.x0 ≠ 0)
    (hx1 : t.x1 = 0) (hx2 : t.x2 = 0) :
    t.Diamond ↔ t.g21 = 0 ∨ t.g02 - t.g20 = t.g01 - t.g10 := by
  simp [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero, sub_eq_zero]

/-- The middle-index presentation of case C. -/
theorem diamond_iff_typeC_middle_nonzero (hx0 : t.x0 = 0)
    (hx1 : t.x1 ≠ 0) (hx2 : t.x2 = 0) :
    t.Diamond ↔ t.g20 = 0 ∨ (t.g12 - t.g21) + (t.g01 - t.g10) = 0 := by
  simp [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero]

/-- The last-index presentation of case C. -/
theorem diamond_iff_typeC_right_nonzero (hx0 : t.x0 = 0)
    (hx1 : t.x1 = 0) (hx2 : t.x2 ≠ 0) :
    t.Diamond ↔ t.g10 = 0 ∨ t.g02 - t.g20 = t.g12 - t.g21 := by
  simp [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2, mul_eq_zero, sub_eq_zero]

/-- Case D (3.18) has no additional coefficient constraints. -/
theorem diamond_of_typeD (hx0 : t.x0 = 0) (hx1 : t.x1 = 0) (hx2 : t.x2 = 0) :
    t.Diamond := by
  simp [Diamond, lambda01, lambda02, lambda12, hx0, hx1, hx2]

/-- The union of the eight source-coefficient patterns in §3. -/
inductive ClassifiedRates (t : Triangle K) : Prop where
  | typeA (hx0 : t.x0 ≠ 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 ≠ 0)
      (rates : t.TypeAI ∨ t.TypeAII)
  | typeBLeft (hx0 : t.x0 = 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 ≠ 0)
      (rates : t.TypeB1LeftZero ∨ t.TypeB4)
  | typeBMiddle (hx0 : t.x0 ≠ 0) (hx1 : t.x1 = 0) (hx2 : t.x2 ≠ 0)
      (rates : t.TypeB1MiddleZero ∨ t.TypeB2)
  | typeBRight (hx0 : t.x0 ≠ 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 = 0)
      (rates : t.TypeB1RightZero ∨ t.TypeB3)
  | typeCLeft (hx0 : t.x0 ≠ 0) (hx1 : t.x1 = 0) (hx2 : t.x2 = 0)
      (rates : t.g21 = 0 ∨ t.g02 - t.g20 = t.g01 - t.g10)
  | typeCMiddle (hx0 : t.x0 = 0) (hx1 : t.x1 ≠ 0) (hx2 : t.x2 = 0)
      (rates : t.g20 = 0 ∨ (t.g12 - t.g21) + (t.g01 - t.g10) = 0)
  | typeCRight (hx0 : t.x0 = 0) (hx1 : t.x1 = 0) (hx2 : t.x2 ≠ 0)
      (rates : t.g10 = 0 ∨ t.g02 - t.g20 = t.g12 - t.g21)
  | typeD (hx0 : t.x0 = 0) (hx1 : t.x1 = 0) (hx2 : t.x2 = 0)

/-- The three-generator families in §3 exhaust the solutions of the
diamond equations and every listed family satisfies the equations. -/
theorem diamond_iff_classifiedRates [CharZero K] (hf : t.ForwardNonzero) :
    t.Diamond ↔ t.ClassifiedRates := by
  constructor
  · intro hd
    by_cases hx0 : t.x0 = 0 <;> by_cases hx1 : t.x1 = 0 <;> by_cases hx2 : t.x2 = 0
    · exact .typeD hx0 hx1 hx2
    · exact .typeCRight hx0 hx1 hx2 ((t.diamond_iff_typeC_right_nonzero hx0 hx1 hx2).mp hd)
    · exact .typeCMiddle hx0 hx1 hx2 ((t.diamond_iff_typeC_middle_nonzero hx0 hx1 hx2).mp hd)
    · exact .typeBLeft hx0 hx1 hx2 ((t.diamond_iff_typeB_left_zero hf hx0 hx1 hx2).mp hd)
    · exact .typeCLeft hx0 hx1 hx2 ((t.diamond_iff_typeC_left_nonzero hx0 hx1 hx2).mp hd)
    · exact .typeBMiddle hx0 hx1 hx2 ((t.diamond_iff_typeB_middle_zero hx0 hx1 hx2).mp hd)
    · exact .typeBRight hx0 hx1 hx2 ((t.diamond_iff_typeB_right_zero hf hx0 hx1 hx2).mp hd)
    · exact .typeA hx0 hx1 hx2 ((t.diamond_iff_typeA hf hx0 hx1 hx2).mp hd)
  · intro h
    cases h with
    | typeA hx0 hx1 hx2 rates => exact (t.diamond_iff_typeA hf hx0 hx1 hx2).mpr rates
    | typeBLeft hx0 hx1 hx2 rates => exact (t.diamond_iff_typeB_left_zero hf hx0 hx1 hx2).mpr rates
    | typeBMiddle hx0 hx1 hx2 rates => exact (t.diamond_iff_typeB_middle_zero hx0 hx1 hx2).mpr rates
    | typeBRight hx0 hx1 hx2 rates => exact (t.diamond_iff_typeB_right_zero hf hx0 hx1 hx2).mpr rates
    | typeCLeft hx0 hx1 hx2 rates => exact (t.diamond_iff_typeC_left_nonzero hx0 hx1 hx2).mpr rates
    | typeCMiddle hx0 hx1 hx2 rates => exact (t.diamond_iff_typeC_middle_nonzero hx0 hx1 hx2).mpr rates
    | typeCRight hx0 hx1 hx2 rates => exact (t.diamond_iff_typeC_right_nonzero hx0 hx1 hx2).mpr rates
    | typeD hx0 hx1 hx2 => exact t.diamond_of_typeD hx0 hx1 hx2

end DiffusionAlgebras.Triangle
