module

public import DiffusionAlgebras.DiamondPBW
public import DiffusionAlgebras.ThreeGenerators
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! The PBW criterion for four generators and the blending in Appendix B, case 12. -/

@[expose] public section

namespace DiffusionAlgebras

/-- For four ordered generators, exactly four cubic overlaps need checking. -/
theorem Parameters.diamond_fin_four_iff {K : Type*} [Ring K]
    (p : Parameters (Fin 4) K) :
    p.Diamond ↔ (p.triangle 0 1 2).Diamond ∧ (p.triangle 0 1 3).Diamond ∧
      (p.triangle 0 2 3).Diamond ∧ (p.triangle 1 2 3).Diamond := by
  constructor
  · intro h
    exact ⟨h 0 1 2 (by decide) (by decide), h 0 1 3 (by decide) (by decide),
      h 0 2 3 (by decide) (by decide), h 1 2 3 (by decide) (by decide)⟩
  · rintro ⟨h012, h013, h023, h123⟩ a b c hab hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | exact h012 | exact h013 | exact h023 | exact h123 |
        (exfalso; first | exact (by decide : ¬ _) hab | exact (by decide : ¬ _) hbc)

/-- A complete test for four-generator PBW rate tables, using the explicit
three-generator classification on each of the four restrictions. -/
theorem Parameters.orderedWords_linearIndependent_iff_four_classifiedRates
    {K : Type*} [Field K] [CharZero K] (p : Parameters (Fin 4) K)
    (hf : p.ForwardNonzero) :
    LinearIndependent K p.orderedWord ↔
      (p.triangle 0 1 2).ClassifiedRates ∧ (p.triangle 0 1 3).ClassifiedRates ∧
      (p.triangle 0 2 3).ClassifiedRates ∧ (p.triangle 1 2 3).ClassifiedRates := by
  rw [p.orderedWords_linearIndependent_iff_diamond hf, p.diamond_fin_four_iff]
  have h01 : (0 : Fin 4) < 1 := by decide
  have h02 : (0 : Fin 4) < 2 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h13 : (1 : Fin 4) < 3 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  rw [(p.triangle 0 1 2).diamond_iff_classifiedRates (hf.triangle h01 h12),
    (p.triangle 0 1 3).diamond_iff_classifiedRates (hf.triangle h01 h13),
    (p.triangle 0 2 3).diamond_iff_classifiedRates (hf.triangle h02 h23),
    (p.triangle 1 2 3).diamond_iff_classifiedRates (hf.triangle h12 h23)]

/-- Glue two triples of type B(2) along generators 0 and 3, as in (B.13).
The extra parameter `reverse` allows the reverse rate between generators
1 and 2 to be varied, so that the condition (B.14) can be derived. -/
def bTwoMiddle {K : Type*} [Ring K]
    (x0 x3 core delta f01 f02 f12 f13 f23 reverse : K) : Parameters (Fin 4) K where
  x i := match i.val with
    | 0 => x0
    | 3 => x3
    | _ => 0
  g i j := match i.val, j.val with
    | 0, 1 => f01
    | 0, 2 => f02
    | 0, 3 => core
    | 1, 2 => f12
    | 1, 3 => f13
    | 2, 1 => reverse
    | 2, 3 => f23
    | 3, 0 => core - delta
    | _, _ => 0

/-- Two independent mixed-rate pairs force the reverse rate to vanish.
When the pairs coincide, the zero-product relation is optional. -/
theorem bTwoMiddle_diamond_iff {K : Type*} [Field K]
    (x0 x3 core delta f01 f02 f12 f13 f23 reverse : K)
    (hx0 : x0 ≠ 0) (hx3 : x3 ≠ 0) :
    (bTwoMiddle x0 x3 core delta f01 f02 f12 f13 f23 reverse).Diamond ↔
      reverse = 0 ∨ (f01 = f02 ∧ f13 = f23) := by
  let p := bTwoMiddle x0 x3 core delta f01 f02 f12 f13 f23 reverse
  have h012 : (p.triangle 0 1 2).Diamond ↔ reverse = 0 ∨ f01 = f02 := by
    simp [p, bTwoMiddle, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12]
    simp only [hx0, false_or, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  have h123 : (p.triangle 1 2 3).Diamond ↔ reverse = 0 ∨ f13 = f23 := by
    simp [p, bTwoMiddle, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12]
    simp only [hx3, false_or, sub_eq_zero]
  have h013 : (p.triangle 0 1 3).Diamond := by
    simp [p, bTwoMiddle, Parameters.triangle, Triangle.Diamond]
  have h023 : (p.triangle 0 2 3).Diamond := by
    simp [p, bTwoMiddle, Parameters.triangle, Triangle.Diamond]
  change p.Diamond ↔ _
  simp only [p.diamond_fin_four_iff, h012, h013, h023, h123, true_and]
  exact or_and_left.symm

/-- (B.13) and (B.14) satisfy the Diamond conditions. -/
theorem bTwoMiddle_B14 {K : Type*} [Field K]
    (x0 x3 core delta f01 f02 f12 f13 f23 : K) (hx0 : x0 ≠ 0) (hx3 : x3 ≠ 0) :
    (bTwoMiddle x0 x3 core delta f01 f02 f12 f13 f23 0).Diamond :=
  (bTwoMiddle_diamond_iff _ _ _ _ _ _ _ _ _ _ hx0 hx3).mpr (Or.inl rfl)

end DiffusionAlgebras
