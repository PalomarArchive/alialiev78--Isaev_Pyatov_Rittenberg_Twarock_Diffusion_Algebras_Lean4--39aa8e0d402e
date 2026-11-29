module

public import DiffusionAlgebras.ContextEvaluation

/-! Disjoint first reductions in a contextual evaluation. -/

public section

namespace DiffusionAlgebras.Parameters

/-- Evaluations of two disjoint first reductions agree whenever the evaluation
respects all rewrites on the smaller words that those reductions produce. -/
theorem contextualValue_disjoint
    {n : Nat} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : Parameters (Fin n) K) (value : Word n → V)
    (pre mid post : Word n) (a b c d : Fin n) (hab : a < b) (hcd : c < d)
    (below : p.RewritesBelow value (pre ++ a :: b :: mid ++ c :: d :: post)) :
    p.contextualValue value pre (mid ++ c :: d :: post) a b =
      p.contextualValue value (pre ++ a :: b :: mid) post c d := by
  have leftSwap := below (pre ++ b :: a :: mid) post c d hcd (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.swap pre (mid ++ c :: d :: post) hab).weight_lt)
  have leftFirst := below (pre ++ a :: mid) post c d hcd (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.keepFirst pre (mid ++ c :: d :: post) hab).weight_lt)
  have leftSecond := below (pre ++ b :: mid) post c d hcd (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.keepSecond pre (mid ++ c :: d :: post) hab).weight_lt)
  have rightSwap := below pre (mid ++ d :: c :: post) a b hab (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.swap (pre ++ a :: b :: mid) post hcd).weight_lt)
  have rightFirst := below pre (mid ++ c :: post) a b hab (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.keepFirst (pre ++ a :: b :: mid) post hcd).weight_lt)
  have rightSecond := below pre (mid ++ d :: post) a b hab (by
    simpa only [List.append_assoc, List.cons_append] using
      (SupportStep.keepSecond (pre ++ a :: b :: mid) post hcd).weight_lt)
  simp only [contextualValue, PairRule.evaluate, List.append_assoc, List.cons_append,
    List.nil_append] at leftSwap leftFirst leftSecond rightSwap rightFirst rightSecond ⊢
  rw [leftSwap, leftFirst, leftSecond, rightSwap, rightFirst, rightSecond]
  simpa only [PairRule.evaluate, List.append_assoc, List.cons_append, List.nil_append] using
    disjoint_pair_evaluations_commute
      (PairRule.ofRates (p.g a b) (p.g b a) (p.x a) (p.x b))
      (PairRule.ofRates (p.g c d) (p.g d c) (p.x c) (p.x d))
      a b c d pre mid post value

end DiffusionAlgebras.Parameters
