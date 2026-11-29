module

public import DiffusionAlgebras.Diamond
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module

/-! The symbolic cubic coefficients calculate the reductions in any associative algebra. -/

@[expose] public section

namespace DiffusionAlgebras

namespace CubicNormalForm

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

def eval (n : CubicNormalForm K) (d0 d1 d2 : A) : A :=
  n.c210 • ((d2 * d1) * d0) + n.c21 • (d2 * d1) + n.c20 • (d2 * d0) +
    n.c10 • (d1 * d0) + n.c0 • d0 + n.c1 • d1 + n.c2 • d2

variable (a b c : PairRule K) (d0 d1 d2 : A)
  (h01 : d0 * d1 = a.swap • (d1 * d0) + a.first • d0 + a.second • d1)
  (h02 : d0 * d2 = b.swap • (d2 * d0) + b.first • d0 + b.second • d2)
  (h12 : d1 * d2 = c.swap • (d2 * d1) + c.first • d1 + c.second • d2)

include h01 h02 h12 in
theorem eval_left : (left a b c).eval d0 d1 d2 = (d0 * d1) * d2 := by
  have h102 : (d1 * d0) * d2 =
      b.swap • ((d1 * d2) * d0) + b.first • (d1 * d0) + b.second • (d1 * d2) := by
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
    _ = (left a b c).eval d0 d1 d2 := by
      rw [h102, h120, h02, h12]
      simp only [eval, left]
      module

include h01 h02 h12 in
theorem eval_right : (right a b c).eval d0 d1 d2 = (d0 * d1) * d2 := by
  have h021 : (d0 * d2) * d1 =
      b.swap • (d2 * (d0 * d1)) + b.first • (d0 * d1) + b.second • (d2 * d1) := by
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
    _ = (right a b c).eval d0 d1 d2 := by
      rw [h021, h201, h01, h02]
      simp only [eval, right]
      module

end CubicNormalForm

namespace Triangle

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def Holds (t : Triangle K) (d0 d1 d2 : A) : Prop :=
  d0 * d1 = t.rule01.swap • (d1 * d0) + t.rule01.first • d0 + t.rule01.second • d1 ∧
  d0 * d2 = t.rule02.swap • (d2 * d0) + t.rule02.first • d0 + t.rule02.second • d2 ∧
  d1 * d2 = t.rule12.swap • (d2 * d1) + t.rule12.first • d1 + t.rule12.second • d2

/-- Necessity of the six equations when the coefficients on ordered words
    are unique. Only the seven words at this overlap are needed. -/
theorem diamond_of_ordered_coefficients_unique (t : Triangle K) (h : t.ForwardNonzero)
    {d0 d1 d2 : A} (relations : t.Holds d0 d1 d2)
    (unique : Function.Injective (fun n : CubicNormalForm K => n.eval d0 d1 d2)) :
    t.Diamond := by
  obtain ⟨h01, h02, h12⟩ := relations
  apply (t.leftNormal_eq_rightNormal_iff h).mp
  apply unique
  exact (CubicNormalForm.eval_left t.rule01 t.rule02 t.rule12 d0 d1 d2 h01 h02 h12).trans
    (CubicNormalForm.eval_right t.rule01 t.rule02 t.rule12 d0 d1 d2 h01 h02 h12).symm

end Triangle
end DiffusionAlgebras
