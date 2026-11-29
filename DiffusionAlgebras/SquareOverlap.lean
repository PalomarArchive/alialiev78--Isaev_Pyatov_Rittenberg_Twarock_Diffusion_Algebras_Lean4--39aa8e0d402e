module

public import DiffusionAlgebras.SquareRates
public import DiffusionAlgebras.SquareCubicContext
public import DiffusionAlgebras.WeightedConfluence

/-! Contextual overlap for the extended three-generator rules in §5. -/

@[expose] public section

namespace DiffusionAlgebras.SquareParameters

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem eval01 (q : SquareParameters K) (value : Word 3 → V) :
    (q.rules 0 1).eval value = (q.rule 0 1).evaluate 0 1 value := by
  have h : (1 : Fin 3) ≠ 2 := by decide
  simp [SquareParameters.rules, WeightedSupport.eval, PairRule.evaluate, h, add_assoc]

private theorem eval02 (q : SquareParameters K) (value : Word 3 → V) :
    (q.rules 0 2).eval value = (q.rule 0 2).evaluateWithSquare q.square 0 1 2 value := by
  simp [SquareParameters.rules, WeightedSupport.eval, PairRule.evaluate,
    PairRule.evaluateWithSquare, add_assoc]

private theorem eval12 (q : SquareParameters K) (value : Word 3 → V) :
    (q.rules 1 2).eval value = (q.rule 1 2).evaluate 1 2 value := by
  have h : (1 : Fin 3) ≠ 0 := by decide
  simp [SquareParameters.rules, WeightedSupport.eval, PairRule.evaluate, h, add_assoc]

/-- The first rewrites 01 and 12 agree when evaluation is already compatible
with the rules on every smaller word. -/
theorem overlap_eq (q : SquareParameters K) (hd : q.CubicCoherent) (value : Word 3 → V)
    (pre post : Word 3)
    (below : WeightedSupport.RewritesBelow q.rules squareReductionWeight value
      (pre ++ (0 : Fin 3) :: 1 :: 2 :: post)) :
    (q.rules 0 1).eval (fun w => value (pre ++ w ++ 2 :: post)) =
      (q.rules 1 2).eval (fun w => value ((pre ++ [0]) ++ w ++ post)) := by
  let f : Word 3 → V := fun w => value (pre ++ w ++ post)
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h102lt := (SupportStep.swap pre (2 :: post) h01).squareWeight_lt
  have h021lt :
      squareReductionWeight (pre ++ (0 : Fin 3) :: 2 :: 1 :: post) <
        squareReductionWeight (pre ++ (0 : Fin 3) :: 1 :: 2 :: post) := by
    have h := (SupportStep.swap (pre ++ [0]) post h12).squareWeight_lt
    rwa [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at h
  have hAC : f [0, 2] = (q.rule 0 2).evaluateWithSquare q.square 0 1 2 f := by
    simpa only [f, eval02, List.append_assoc, List.cons_append, List.nil_append] using
      below pre post 0 2 h02 (SupportStep.keepFirst pre (2 :: post) h01).squareWeight_lt
  have hBC : f [1, 2] = (q.rule 1 2).evaluate 1 2 f := by
    simpa only [f, eval12, List.append_assoc, List.cons_append, List.nil_append] using
      below pre post 1 2 h12 (SupportStep.keepSecond pre (2 :: post) h01).squareWeight_lt
  have hAB : f [0, 1] = (q.rule 0 1).evaluate 0 1 f := by
    have hlt :
        squareReductionWeight (pre ++ (0 : Fin 3) :: 1 :: post) <
          squareReductionWeight (pre ++ (0 : Fin 3) :: 1 :: 2 :: post) := by
      have h := (SupportStep.keepFirst (pre ++ [0]) post h12).squareWeight_lt
      rwa [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at h
    simpa only [f, eval01, List.append_assoc, List.cons_append, List.nil_append] using
      below pre post 0 1 h01 hlt
  have hBAC : f [1, 0, 2] = (q.rule 0 2).evaluateWithSquare q.square 0 1 2
      (fun tail => f (1 :: tail)) := by
    have hlt :
        squareReductionWeight ((pre ++ [(1 : Fin 3)]) ++ 0 :: 2 :: post) <
          squareReductionWeight (pre ++ (0 : Fin 3) :: 1 :: 2 :: post) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h102lt
    simpa only [f, eval02, List.append_assoc, List.cons_append, List.nil_append] using
      below (pre ++ [1]) post 0 2 h02 hlt
  have hBCA : f [1, 2, 0] = (q.rule 1 2).evaluate 1 2 (fun front => f (front ++ [0])) := by
    have hlt :
        squareReductionWeight (pre ++ (1 : Fin 3) :: 2 :: 0 :: post) <
          squareReductionWeight (pre ++ (1 : Fin 3) :: 0 :: 2 :: post) := by
      have h := (SupportStep.swap (pre ++ [1]) post h02).squareWeight_lt
      rwa [List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append] at h
    simpa only [f, eval12, List.append_assoc, List.cons_append, List.nil_append] using
      below pre (0 :: post) 1 2 h12 (Nat.lt_trans hlt h102lt)
  have hACB : f [0, 2, 1] = (q.rule 0 2).evaluateWithSquare q.square 0 1 2
      (fun front => f (front ++ [1])) := by
    simpa only [f, eval02, List.append_assoc, List.cons_append, List.nil_append] using
      below pre (1 :: post) 0 2 h02 h021lt
  have hCAB : f [2, 0, 1] = (q.rule 0 1).evaluate 0 1 (fun tail => f (2 :: tail)) := by
    have hlt :
        squareReductionWeight ((pre ++ [(2 : Fin 3)]) ++ 0 :: 1 :: post) <
          squareReductionWeight (pre ++ (0 : Fin 3) :: 1 :: 2 :: post) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        Nat.lt_trans (SupportStep.swap pre (1 :: post) h02).squareWeight_lt h021lt
    simpa only [f, eval01, List.append_assoc, List.cons_append, List.nil_append] using
      below (pre ++ [2]) post 0 1 h01 hlt
  simpa only [f, eval01, eval12, List.append_assoc, List.cons_append, List.nil_append] using
    extended_cubic_pair_evaluations_agree (q.rule 0 1) (q.rule 0 2) (q.rule 1 2)
      q.square 0 1 2 f hd hAC hBC hAB hBAC hBCA hACB hCAB

end DiffusionAlgebras.SquareParameters
