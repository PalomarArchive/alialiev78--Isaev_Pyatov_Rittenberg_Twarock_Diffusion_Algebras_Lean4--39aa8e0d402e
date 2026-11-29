module

public import DiffusionAlgebras.Generalizations
public import DiffusionAlgebras.SquareDisjointContext
public import DiffusionAlgebras.SquareTermination

/-! Normalized rates for §5, with one additional square in the 02-rule. -/

@[expose] public section

namespace DiffusionAlgebras

/-- The scalar on the square is the coefficient in the oriented rule,
so it is `-w/g₀₂` in (5.1) and (5.2). -/
structure SquareParameters (K : Type*) where
  base : Parameters (Fin 3) K
  square : K

namespace SquareParameters

variable {K : Type*} [Field K]

def rule (p : SquareParameters K) (a b : Fin 3) : PairRule K :=
  PairRule.ofRates (p.base.g a b) (p.base.g b a) (p.base.x a) (p.base.x b)

def rules (p : SquareParameters K) (a b : Fin 3) : WeightedSupport (Fin 3) K :=
  [([b, a], (p.rule a b).swap), ([a], (p.rule a b).first), ([b], (p.rule a b).second)] ++
    if a = 0 ∧ b = 2 then [([1, 1], p.square)] else []

def CubicCoherent (p : SquareParameters K) : Prop :=
  ExtendedCubicNormalForm.left (p.rule 0 1) (p.rule 0 2) (p.rule 1 2) p.square =
    ExtendedCubicNormalForm.right (p.rule 0 1) (p.rule 0 2) (p.rule 1 2) p.square

theorem weight_lt_of_mem_rules (p : SquareParameters K) (u v : Word 3) (a b : Fin 3)
    (hab : a < b) (t : Word 3 × K) (ht : t ∈ p.rules a b) :
    squareReductionWeight (u ++ t.1 ++ v) < squareReductionWeight (u ++ a :: b :: v) := by
  rw [rules, List.mem_append] at ht
  rcases ht with ht | ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (SupportStep.swap u v hab).squareWeight_lt
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (SupportStep.keepFirst u v hab).squareWeight_lt
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (SupportStep.keepSecond u v hab).squareWeight_lt
  · by_cases h : a = 0 ∧ b = 2
    · obtain ⟨rfl, rfl⟩ := h
      simp only [true_and, ite_true, List.mem_singleton] at ht
      subst t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        squareReplacement_weight_lt u v
    · simp only [ite_eq_right h, List.not_mem_nil] at ht

/-- Convert a triangle in the paper's rate coordinates to a three-letter
rewrite system with one normalized square coefficient. -/
def ofTriangle (t : Triangle K) (square : K) : SquareParameters K where
  square := square
  base :=
    { g := fun a b => match a.val, b.val with
        | 0, 1 => t.g01
        | 0, 2 => t.g02
        | 1, 2 => t.g12
        | 1, 0 => t.g10
        | 2, 0 => t.g20
        | 2, 1 => t.g21
        | _, _ => 0
      x := fun a => match a.val with
        | 0 => t.x0
        | 1 => t.x1
        | _ => t.x2 }

/-- Normalized coefficients of (5.1). -/
def quantumLieB1 (g gβ Λ x₀ x₂ w : K) : SquareParameters K :=
  ofTriangle (quantumLieB1Triangle g gβ Λ x₀ x₂) (-w / g)

/-- Normalized coefficients of (5.2). -/
def quantumLieB2 (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K) : SquareParameters K :=
  ofTriangle (quantumLieB2Triangle g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂) (-w / g₀₂)

end SquareParameters
end DiffusionAlgebras
