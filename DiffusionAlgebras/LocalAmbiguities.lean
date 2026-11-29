module

public import DiffusionAlgebras.Diamond
public import DiffusionAlgebras.WordReduction
public import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Module

/-! Positions of adjacent rewrites and commutation for disjoint pairs. -/

@[expose] public section

namespace DiffusionAlgebras

/-- A strictly increasing adjacent pair in a word, recorded by its position. -/
structure AdjacentRise {n : Nat} (w : Word n) where
  position : Nat
  first : Fin n
  second : Fin n
  getFirst : w[position]? = some first
  getSecond : w[position + 1]? = some second
  increasing : first < second

/-- Distinct redexes either use disjoint positions or overlap in a strictly
increasing triple. This excludes inclusion ambiguities for pairs. -/
theorem AdjacentRise.separated_or_cubic {n : Nat} {w : Word n}
    (r s : AdjacentRise w) (h : r.position < s.position) :
    r.position + 1 < s.position ∨
      (r.position + 1 = s.position ∧ r.second = s.first ∧
        r.first < r.second ∧ r.second < s.second) := by
  by_cases hsep : r.position + 1 < s.position
  · exact Or.inl hsep
  · have hs : r.position + 1 = s.position := by omega
    have hget := r.getSecond
    rw [hs] at hget
    have hmiddle := Option.some.inj (hget.symm.trans s.getFirst)
    exact Or.inr ⟨hs, hmiddle, r.increasing, hmiddle ▸ s.increasing⟩

/-- Replacing a pair by its three supported monomials in a linear evaluation. -/
def PairRule.evaluate {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (r : PairRule K) (a b : I) (value : List I → V) : V :=
  r.swap • value [b, a] + r.first • value [a] + r.second • value [b]

/-- Two disjoint rewrites give the same linear combination of contextual
words in either order. The evaluation of each resulting word is arbitrary. -/
theorem disjoint_pair_evaluations_commute
    {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (r s : PairRule K) (a b c d : I) (pre mid post : List I) (value : List I → V) :
    r.evaluate a b (fun replacement =>
      s.evaluate c d (fun replacement' => value (pre ++ replacement ++ mid ++ replacement' ++ post))) =
    s.evaluate c d (fun replacement' =>
      r.evaluate a b (fun replacement => value (pre ++ replacement ++ mid ++ replacement' ++ post))) := by
  simp only [PairRule.evaluate]
  module

/-- Evaluate a cubic coefficient vector inside any fixed surrounding word.
The surrounding context is part of `value`, which need not be multiplicative. -/
def CubicNormalForm.evaluateWords {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (m : CubicNormalForm K) (a b c : I) (value : List I → V) : V :=
  m.c210 • value [c, b, a] + m.c21 • value [c, b] + m.c20 • value [c, a] +
    m.c10 • value [b, a] + m.c0 • value [a] + m.c1 • value [b] + m.c2 • value [c]

section Cubic
variable {I K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  (r s t : PairRule K) (a b c : I) (value : List I → V)
  (hAC : value [a, c] = s.evaluate a c value)
  (hBC : value [b, c] = t.evaluate b c value)
  (hAB : value [a, b] = r.evaluate a b value)

include hAC hBC in
/-- The left reduction of a cubic word makes use of the smaller words BAC,
BCA, AC and BC. -/
theorem left_cubic_evaluation
    (hBAC : value [b, a, c] = s.evaluate a c (fun tail => value (b :: tail)))
    (hBCA : value [b, c, a] = t.evaluate b c (fun front => value (front ++ [a]))) :
    r.evaluate a b (fun front => value (front ++ [c])) =
      (CubicNormalForm.left r s t).evaluateWords a b c value := by
  simp only [PairRule.evaluate, List.cons_append, List.nil_append] at *
  rw [hBAC, hBCA, hAC, hBC]
  simp only [CubicNormalForm.evaluateWords, CubicNormalForm.left]
  module

include hAC hAB in
/-- The right reduction of a cubic word makes use of the smaller words ACB,
CAB, AB and AC. -/
theorem right_cubic_evaluation
    (hACB : value [a, c, b] = s.evaluate a c (fun front => value (front ++ [b])))
    (hCAB : value [c, a, b] = r.evaluate a b (fun tail => value (c :: tail))) :
    t.evaluate b c (fun tail => value (a :: tail)) =
      (CubicNormalForm.right r s t).evaluateWords a b c value := by
  simp only [PairRule.evaluate, List.cons_append, List.nil_append] at *
  rw [hACB, hCAB, hAB, hAC]
  simp only [CubicNormalForm.evaluateWords, CubicNormalForm.right]
  module

end Cubic

/-- The overlap is coherent in a linear evaluation that respects the
subsequent smaller reductions, provided the six equations hold. -/
theorem cubic_pair_evaluations_agree {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : Triangle K) (hf : p.ForwardNonzero) (hd : p.Diamond)
    (a b c : I) (value : List I → V)
    (hAC : value [a, c] = p.rule02.evaluate a c value)
    (hBC : value [b, c] = p.rule12.evaluate b c value)
    (hAB : value [a, b] = p.rule01.evaluate a b value)
    (hBAC : value [b, a, c] = p.rule02.evaluate a c (fun tail => value (b :: tail)))
    (hBCA : value [b, c, a] = p.rule12.evaluate b c (fun front => value (front ++ [a])))
    (hACB : value [a, c, b] = p.rule02.evaluate a c (fun front => value (front ++ [b])))
    (hCAB : value [c, a, b] = p.rule01.evaluate a b (fun tail => value (c :: tail))) :
    p.rule01.evaluate a b (fun front => value (front ++ [c])) =
      p.rule12.evaluate b c (fun tail => value (a :: tail)) := by
  rw [left_cubic_evaluation p.rule01 p.rule02 p.rule12 a b c value hAC hBC hBAC hBCA,
    right_cubic_evaluation p.rule01 p.rule02 p.rule12 a b c value hAC hAB hACB hCAB]
  change p.leftNormal.evaluateWords a b c value = p.rightNormal.evaluateWords a b c value
  rw [(p.leftNormal_eq_rightNormal_iff hf).mpr hd]

end DiffusionAlgebras
