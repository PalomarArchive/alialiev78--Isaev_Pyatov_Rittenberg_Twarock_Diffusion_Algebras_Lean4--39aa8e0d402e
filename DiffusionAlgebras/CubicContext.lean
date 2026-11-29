module

public import DiffusionAlgebras.ContextEvaluation
import Mathlib.Order.Fin.Basic

/-! The cubic ambiguity inside arbitrary left and right word contexts. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two overlapping rewrites of an increasing triple give the same value if the
cubic Diamond equations hold and evaluation respects rewrites of smaller words. -/
theorem contextualValue_overlap (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (value : Word n → V)
    (pre post : Word n) (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (below : p.RewritesBelow value (pre ++ a :: b :: c :: post)) :
    p.contextualValue value pre (c :: post) a b =
      p.contextualValue value (pre ++ [a]) post b c := by
  let f : Word n → V := fun w => value (pre ++ w ++ post)
  let t := p.triangle a b c
  have hac : a < c := lt_trans hab hbc
  have ba_lt := (SupportStep.swap pre (c :: post) hab).weight_lt
  have cb_lt :
      wordReductionWeight (pre ++ a :: c :: b :: post) <
        wordReductionWeight (pre ++ a :: b :: c :: post) := by
    simpa only [List.append_assoc, List.singleton_append] using
      (SupportStep.swap (pre ++ [a]) post hbc).weight_lt
  have hAC : f [a, c] = t.rule02.evaluate a c f := by
    simpa only [f, t, contextualValue, triangle, Triangle.rule02, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using
      below pre post a c hac (SupportStep.keepFirst pre (c :: post) hab).weight_lt
  have hBC : f [b, c] = t.rule12.evaluate b c f := by
    simpa only [f, t, contextualValue, triangle, Triangle.rule12, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using
      below pre post b c hbc (SupportStep.keepSecond pre (c :: post) hab).weight_lt
  have hAB : f [a, b] = t.rule01.evaluate a b f := by
    have lt :
        wordReductionWeight (pre ++ a :: b :: post) <
          wordReductionWeight (pre ++ a :: b :: c :: post) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (SupportStep.keepFirst (pre ++ [a]) post hbc).weight_lt
    simpa only [f, t, contextualValue, triangle, Triangle.rule01, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using below pre post a b hab lt
  have hBAC : f [b, a, c] = t.rule02.evaluate a c (fun tail => f (b :: tail)) := by
    have lt :
        wordReductionWeight ((pre ++ [b]) ++ a :: c :: post) <
          wordReductionWeight (pre ++ a :: b :: c :: post) := by
      simpa only [List.append_assoc, List.singleton_append] using ba_lt
    simpa only [f, t, contextualValue, triangle, Triangle.rule02, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using
      below (pre ++ [b]) post a c hac lt
  have hBCA : f [b, c, a] = t.rule12.evaluate b c (fun front => f (front ++ [a])) := by
    have swap_lt :
        wordReductionWeight (pre ++ b :: c :: a :: post) <
          wordReductionWeight (pre ++ b :: a :: c :: post) := by
      simpa only [List.append_assoc, List.singleton_append] using
        (SupportStep.swap (pre ++ [b]) post hac).weight_lt
    simpa only [f, t, contextualValue, triangle, Triangle.rule12, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using
      below pre (a :: post) b c hbc (lt_trans swap_lt ba_lt)
  have hACB : f [a, c, b] = t.rule02.evaluate a c (fun front => f (front ++ [b])) := by
    simpa only [f, t, contextualValue, triangle, Triangle.rule02, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using below pre (b :: post) a c hac cb_lt
  have hCAB : f [c, a, b] = t.rule01.evaluate a b (fun tail => f (c :: tail)) := by
    have lt :
        wordReductionWeight ((pre ++ [c]) ++ a :: b :: post) <
          wordReductionWeight (pre ++ a :: b :: c :: post) := by
      simpa only [List.append_assoc, List.singleton_append] using
        lt_trans (SupportStep.swap pre (b :: post) hac).weight_lt cb_lt
    simpa only [f, t, contextualValue, triangle, Triangle.rule01, PairRule.evaluate,
      List.append_assoc, List.cons_append, List.nil_append] using
      below (pre ++ [c]) post a b hab lt
  simpa only [f, t, contextualValue, triangle, Triangle.rule01, Triangle.rule12,
    PairRule.evaluate, List.append_assoc, List.cons_append, List.nil_append] using
    cubic_pair_evaluations_agree t (hf.triangle hab hbc) (hd a b c hab hbc)
      a b c f hAC hBC hAB hBAC hBCA hACB hCAB

end DiffusionAlgebras.Parameters
