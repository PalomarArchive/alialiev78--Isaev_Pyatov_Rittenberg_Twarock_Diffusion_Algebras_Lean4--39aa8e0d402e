module

public import DiffusionAlgebras.Overlap
import Mathlib.Tactic.Module

/-!
# The quadratic extensions in §5

The additional square in the 02-rule contributes to only two ordered
words of the critical overlap, 111 and 11. The two reductions below
calculate their coefficients as well as the ordinary cubic normal form.
The two specific families (5.1) and (5.2) resolve this overlap.
-/

@[expose] public section

namespace DiffusionAlgebras

/-- The ordered support of the cubic overlap with an added square in the 02-rule. -/
structure ExtendedCubicNormalForm (K : Type*) where
  ordinary : CubicNormalForm K
  c111 : K
  c11 : K

namespace ExtendedCubicNormalForm

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- The first reduction uses the 01-rule. -/
def left (a b c : PairRule K) (square : K) : ExtendedCubicNormalForm K :=
  ⟨.left a b c, a.swap * square, a.first * square⟩

/-- The first reduction uses the 12-rule. -/
def right (a b c : PairRule K) (square : K) : ExtendedCubicNormalForm K :=
  ⟨.right a b c, c.swap * square, c.second * square⟩

/-- Substitute three elements for the generators. -/
def eval (n : ExtendedCubicNormalForm K) (d0 d1 d2 : A) : A :=
  n.ordinary.eval d0 d1 d2 + n.c111 • ((d1 * d1) * d1) + n.c11 • (d1 * d1)

variable (a b c : PairRule K) (square : K) (d0 d1 d2 : A)
  (h01 : d0 * d1 = a.swap • (d1 * d0) + a.first • d0 + a.second • d1)
  (h02 : d0 * d2 = b.swap • (d2 * d0) + b.first • d0 + b.second • d2 + square • (d1 * d1))
  (h12 : d1 * d2 = c.swap • (d2 * d1) + c.first • d1 + c.second • d2)

include h01 h02 h12 in
theorem eval_left : (left a b c square).eval d0 d1 d2 = (d0 * d1) * d2 := by
  have h102 : (d1 * d0) * d2 =
      b.swap • ((d1 * d2) * d0) + b.first • (d1 * d0) + b.second • (d1 * d2) +
        square • ((d1 * d1) * d1) := by
    rw [mul_assoc, h02]
    simp only [mul_add, mul_smul_comm, ← mul_assoc]
  have h120 : (d1 * d2) * d0 =
      c.swap • ((d2 * d1) * d0) + c.first • (d1 * d0) + c.second • (d2 * d0) := by
    rw [h12]
    simp only [add_mul, smul_mul_assoc]
  symm
  calc
    (d0 * d1) * d2 =
        a.swap • ((d1 * d0) * d2) + a.first • (d0 * d2) + a.second • (d1 * d2) := by
      rw [h01]
      simp only [add_mul, smul_mul_assoc]
    _ = (left a b c square).eval d0 d1 d2 := by
      rw [h102, h120, h02, h12]
      simp only [eval, left, CubicNormalForm.eval, CubicNormalForm.left]
      module

include h01 h02 h12 in
theorem eval_right : (right a b c square).eval d0 d1 d2 = (d0 * d1) * d2 := by
  have h021 : (d0 * d2) * d1 =
      b.swap • (d2 * (d0 * d1)) + b.first • (d0 * d1) + b.second • (d2 * d1) +
        square • ((d1 * d1) * d1) := by
    rw [h02]
    simp only [add_mul, smul_mul_assoc, mul_assoc]
  have h201 : d2 * (d0 * d1) =
      a.swap • ((d2 * d1) * d0) + a.first • (d2 * d0) + a.second • (d2 * d1) := by
    rw [h01]
    simp only [mul_add, mul_smul_comm, ← mul_assoc]
  symm
  calc
    (d0 * d1) * d2 =
        c.swap • ((d0 * d2) * d1) + c.first • (d0 * d1) + c.second • (d0 * d2) := by
      rw [mul_assoc, h12]
      simp only [mul_add, mul_smul_comm, ← mul_assoc]
    _ = (right a b c square).eval d0 d1 d2 := by
      rw [h021, h201, h01, h02]
      simp only [eval, right, CubicNormalForm.eval, CubicNormalForm.right]
      module

/-- Agreement of the ordinary normal forms and the two modified coefficients. -/
theorem left_eq_right (ordinary : CubicNormalForm.left a b c = CubicNormalForm.right a b c)
    (hswap : a.swap = c.swap) (hlinear : a.first = c.second) :
    left a b c square = right a b c square := by
  unfold left right
  rw [ordinary, hswap, hlinear]

end ExtendedCubicNormalForm

section QuantumLie

variable {K : Type*} [Field K]

/-- The rates and linear terms in the B(1) extension (5.1). -/
def quantumLieB1Triangle (g gβ Λ x₀ x₂ : K) : Triangle K :=
  ⟨gβ, g, gβ, gβ - Λ, g - Λ, gβ - Λ, x₀, 0, x₂⟩

/-- In (5.1) the two cubic reductions have the same coefficients for every (w). -/
theorem quantumLieB1_overlap (g gβ Λ x₀ x₂ w : K) (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    let t := quantumLieB1Triangle g gβ Λ x₀ x₂
    ExtendedCubicNormalForm.left t.rule01 t.rule02 t.rule12 (-w / g) =
      ExtendedCubicNormalForm.right t.rule01 t.rule02 t.rule12 (-w / g) := by
  dsimp only
  apply ExtendedCubicNormalForm.left_eq_right
  · apply (Triangle.leftNormal_eq_rightNormal_iff _ ⟨hβ, hg, hβ⟩).mpr
    simp [quantumLieB1Triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
      Triangle.lambda12]
  · rfl
  · simp [quantumLieB1Triangle, Triangle.rule01, Triangle.rule12, PairRule.ofRates]

/-- The rates and linear terms in the B(2) extension (5.2). -/
def quantumLieB2Triangle (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ : K) : Triangle K :=
  ⟨g₀₁, g₀₂, g₁₂, 0, g₂₀, 0, x₀, 0, x₂⟩

/-- In (5.2) the two cubic reductions have the same coefficients for every (w). -/
theorem quantumLieB2_overlap (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    let t := quantumLieB2Triangle g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂
    ExtendedCubicNormalForm.left t.rule01 t.rule02 t.rule12 (-w / g₀₂) =
      ExtendedCubicNormalForm.right t.rule01 t.rule02 t.rule12 (-w / g₀₂) := by
  dsimp only
  apply ExtendedCubicNormalForm.left_eq_right
  · apply (Triangle.leftNormal_eq_rightNormal_iff _ ⟨h₀₁, h₀₂, h₁₂⟩).mpr
    simp [quantumLieB2Triangle, Triangle.Diamond]
  all_goals simp [quantumLieB2Triangle, Triangle.rule01, Triangle.rule12, PairRule.ofRates]

end QuantumLie

end DiffusionAlgebras
