module

public import DiffusionAlgebras.Generalizations
public import DiffusionAlgebras.LocalAmbiguities
import Mathlib.Tactic.Module

/-! Contextual comparison of the cubic reductions for the extensions in §5. -/

@[expose] public section

namespace DiffusionAlgebras

/-- Evaluate the usual three monomials and the additional square of `b`
in a rewrite of the outer letters `a` and `c`. -/
def PairRule.evaluateWithSquare {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (r : PairRule K) (square : K) (a b c : I) (value : List I → V) : V :=
  r.evaluate a c value + square • value [b, b]

/-- Evaluate the nine ordered words of the extended cubic normal form.
The evaluator may include arbitrary surrounding words. -/
def ExtendedCubicNormalForm.evaluateWords
    {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (m : ExtendedCubicNormalForm K) (a b c : I) (value : List I → V) : V :=
  m.ordinary.evaluateWords a b c value + m.c111 • value [b, b, b] + m.c11 • value [b, b]

section Cubic
variable {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  (r s t : PairRule K) (square : K) (a b c : I) (value : List I → V)
  (hAC : value [a, c] = s.evaluateWithSquare square a b c value)
  (hBC : value [b, c] = t.evaluate b c value)
  (hAB : value [a, b] = r.evaluate a b value)

include hAC hBC in
/-- The 01-first reduction in a word evaluator, where the 02-rule also
contributes the square of the middle letter. -/
theorem left_extended_cubic_evaluation
    (hBAC : value [b, a, c] = s.evaluateWithSquare square a b c
      (fun tail => value (b :: tail)))
    (hBCA : value [b, c, a] = t.evaluate b c (fun front => value (front ++ [a]))) :
    r.evaluate a b (fun front => value (front ++ [c])) =
      (ExtendedCubicNormalForm.left r s t square).evaluateWords a b c value := by
  simp only [PairRule.evaluateWithSquare, PairRule.evaluate, List.cons_append, List.nil_append] at *
  rw [hBAC, hBCA, hAC, hBC]
  simp only [ExtendedCubicNormalForm.evaluateWords, ExtendedCubicNormalForm.left,
    CubicNormalForm.evaluateWords, CubicNormalForm.left]
  module

include hAC hAB in
/-- The 12-first reduction in a word evaluator, with the same extension of
the 02-rule. -/
theorem right_extended_cubic_evaluation
    (hACB : value [a, c, b] = s.evaluateWithSquare square a b c
      (fun front => value (front ++ [b])))
    (hCAB : value [c, a, b] = r.evaluate a b (fun tail => value (c :: tail))) :
    t.evaluate b c (fun tail => value (a :: tail)) =
      (ExtendedCubicNormalForm.right r s t square).evaluateWords a b c value := by
  simp only [PairRule.evaluateWithSquare, PairRule.evaluate, List.cons_append, List.nil_append] at *
  rw [hACB, hCAB, hAB, hAC]
  simp only [ExtendedCubicNormalForm.evaluateWords, ExtendedCubicNormalForm.right,
    CubicNormalForm.evaluateWords, CubicNormalForm.right]
  module

/-- Agreement of the extended coefficient vectors resolves the cubic
overlap in every word evaluator that respects the seven smaller rewrites. -/
theorem extended_cubic_pair_evaluations_agree
    (agree : ExtendedCubicNormalForm.left r s t square = .right r s t square)
    (hAC : value [a, c] = s.evaluateWithSquare square a b c value)
    (hBC : value [b, c] = t.evaluate b c value)
    (hAB : value [a, b] = r.evaluate a b value)
    (hBAC : value [b, a, c] = s.evaluateWithSquare square a b c
      (fun tail => value (b :: tail)))
    (hBCA : value [b, c, a] = t.evaluate b c (fun front => value (front ++ [a])))
    (hACB : value [a, c, b] = s.evaluateWithSquare square a b c
      (fun front => value (front ++ [b])))
    (hCAB : value [c, a, b] = r.evaluate a b (fun tail => value (c :: tail))) :
    r.evaluate a b (fun front => value (front ++ [c])) =
      t.evaluate b c (fun tail => value (a :: tail)) := by
  rw [left_extended_cubic_evaluation r s t square a b c value hAC hBC hBAC hBCA,
    right_extended_cubic_evaluation r s t square a b c value hAC hAB hACB hCAB,
    agree]

end Cubic
end DiffusionAlgebras
