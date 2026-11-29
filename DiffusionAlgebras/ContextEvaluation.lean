module

public import DiffusionAlgebras.LocalAmbiguities
import Mathlib.Algebra.Field.Basic

/-! Evaluation of the three monomials produced by a rewrite in context. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def contextualValue (p : Parameters (Fin n) K) (value : Word n → V)
    (u v : Word n) (a b : Fin n) : V :=
  (PairRule.ofRates (p.g a b) (p.g b a) (p.x a) (p.x b)).evaluate a b
    (fun w => value (u ++ w ++ v))

theorem contextualValue_eq (p : Parameters (Fin n) K) (value : Word n → V)
    (u v : Word n) (a b : Fin n) :
    p.contextualValue value u v a b =
      (p.g b a / p.g a b) • value (u ++ b :: a :: v) +
      (p.x b / p.g a b) • value (u ++ a :: v) -
      (p.x a / p.g a b) • value (u ++ b :: v) := by
  simp only [contextualValue, PairRule.evaluate, PairRule.ofRates, List.append_assoc, List.cons_append,
    List.nil_append, neg_div, neg_smul, sub_eq_add_neg]

/-- All words of smaller weight obey the contextual rewrite equation. -/
def RewritesBelow (p : Parameters (Fin n) K) (value : Word n → V) (word : Word n) : Prop :=
  ∀ (u v : Word n) (a b : Fin n), a < b →
    wordReductionWeight (u ++ a :: b :: v) < wordReductionWeight word →
    value (u ++ a :: b :: v) = p.contextualValue value u v a b

end DiffusionAlgebras.Parameters
