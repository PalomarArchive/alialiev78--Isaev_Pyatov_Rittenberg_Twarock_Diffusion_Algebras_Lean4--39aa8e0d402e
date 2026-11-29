module

public import DiffusionAlgebras.SquareOverlap
public import DiffusionAlgebras.WeightedPresentation

/-!
# PBW bases of the quadratic extensions (5.1) and (5.2)

Any first rewrites on disjoint pairs commute. The only intersecting pairs
form 012, whose two contextual expansions agree by the extended cubic
calculation. The decreasing weight lifts these facts to all words.
-/

public section

namespace DiffusionAlgebras.SquareParameters

variable {K : Type*} [Field K]

theorem weightsDecrease (p : SquareParameters K) :
    WeightedSupport.WeightsDecrease p.rules squareReductionWeight :=
  p.weight_lt_of_mem_rules

private theorem increasingTriple_eq {a b c : Fin 3} (hab : a < b) (hbc : b < c) :
    a = 0 ∧ b = 1 ∧ c = 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  change a.val < b.val at hab
  change b.val < c.val at hbc
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

/-- All first-rewrite ambiguities in the modified presentation satisfy
the local test for confluence. -/
theorem firstRewritesAgree (p : SquareParameters K) (hd : p.CubicCoherent)
    {V : Type*} [AddCommGroup V] [Module K V] (value : Word 3 → V) :
    WeightedSupport.FirstRewritesAgree p.rules squareReductionWeight value := by
  intro w below u v u' v' a b a' b' hab hab' hw hw'
  subst w
  cases compare_redex_positions hw' with
  | same => rfl
  | overlapLeft =>
      rcases increasingTriple_eq hab hab' with ⟨rfl, rfl, rfl⟩
      exact p.overlap_eq hd value _ _ below
  | overlapRight =>
      rcases increasingTriple_eq hab' hab with ⟨rfl, rfl, rfl⟩
      symm
      apply p.overlap_eq hd value
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using below
  | disjointLeft =>
      exact WeightedSupport.disjoint_eq_of_rewritesBelow p.rules _ p.weightsDecrease
        value _ _ _ _ _ _ _ hab hab' below
  | disjointRight =>
      symm
      apply WeightedSupport.disjoint_eq_of_rewritesBelow p.rules _ p.weightsDecrease
        value _ _ _ _ _ _ _ hab' hab
      simpa only [List.append_assoc, List.cons_append] using below

/-- The extended cubic criterion gives a basis of the quotient by the
modified relations, indexed by decreasing words. -/
noncomputable def pbwBasis (p : SquareParameters K) (hd : p.CubicCoherent) :
    Module.Basis {w : Word 3 // Descending w} K (WeightedSupport.Presented p.rules) :=
  WeightedSupport.orderedBasisOfEvaluation p.rules squareReductionWeight p.weightsDecrease
    (WeightedSupport.normalForm p.rules squareReductionWeight p.weightsDecrease)
    (WeightedSupport.normalForm_rewrite_of_first_agreement p.rules _ p.weightsDecrease
      (p.firstRewritesAgree hd _))
    (fun w => WeightedSupport.normalForm_of_descending p.rules _ p.weightsDecrease w.property)

@[simp]
theorem pbwBasis_apply (p : SquareParameters K) (hd : p.CubicCoherent)
    (w : {w : Word 3 // Descending w}) :
    p.pbwBasis hd w = WeightedSupport.orderedWord p.rules w :=
  WeightedSupport.orderedBasisOfEvaluation_apply _ _ _ _ _ _ _

/-- The coefficients of (5.1) resolve the only cubic overlap. -/
theorem quantumLieB1_cubicCoherent (g gβ Λ x₀ x₂ w : K) (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    (quantumLieB1 g gβ Λ x₀ x₂ w).CubicCoherent :=
  quantumLieB1_overlap g gβ Λ x₀ x₂ w hg hβ

/-- The coefficients of (5.2) resolve the only cubic overlap. -/
theorem quantumLieB2_cubicCoherent (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).CubicCoherent :=
  quantumLieB2_overlap g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w h₀₁ h₀₂ h₁₂

/-- The PBW basis of (5.1), for arbitrary square coefficient `w`. -/
noncomputable def quantumLieB1_pbwBasis (g gβ Λ x₀ x₂ w : K) (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    Module.Basis {word : Word 3 // Descending word} K
      (WeightedSupport.Presented (quantumLieB1 g gβ Λ x₀ x₂ w).rules) :=
  (quantumLieB1 g gβ Λ x₀ x₂ w).pbwBasis (quantumLieB1_cubicCoherent _ _ _ _ _ _ hg hβ)

/-- The PBW basis of (5.2), for arbitrary square coefficient `w`. -/
noncomputable def quantumLieB2_pbwBasis (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    Module.Basis {word : Word 3 // Descending word} K
      (WeightedSupport.Presented (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).rules) :=
  (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).pbwBasis
    (quantumLieB2_cubicCoherent _ _ _ _ _ _ _ h₀₁ h₀₂ h₁₂)

end DiffusionAlgebras.SquareParameters
