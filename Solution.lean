module

public import DiffusionAlgebras

public section

namespace DiffusionAlgebras.Parameters

variable {B : Type*}

theorem blendBlocks_pbw_iff {n : Nat} {F : Type*} [Field F]
    (x : Fin n → F) (label : Fin n → B) (rates : BlockRates x label)
    (crossForward : Fin n → Fin n → F) (hCore : AgreeOnActive x label rates)
    (hf : ∀ q, (localBlockParameters x label rates q).ForwardNonzero)
    (hCross : ∀ a b, a < b → x a = 0 → x b = 0 → label a ≠ label b →
      crossForward a b ≠ 0) :
    let p := blendBlocks x label rates crossForward
    (LinearIndependent F p.orderedWord ∧ Submodule.span F (Set.range p.orderedWord) = ⊤) ↔
      ∀ q, (localBlockParameters x label rates q).Diamond := by
  have hIndependent := blendBlocks_orderedWords_linearIndependent_iff
    x label rates crossForward hCore hf hCross
  have hForward := blendBlocks_forwardNonzero x label rates crossForward hCore hf hCross
  exact ⟨fun h => hIndependent.mp h.1,
    fun h => ⟨hIndependent.mpr h, (blendBlocks x label rates crossForward).orderedWords_span_top hForward⟩⟩

end DiffusionAlgebras.Parameters

namespace DiffusionAlgebras.SquareParameters

variable {K : Type*} [Field K]

theorem quantumLieB1_pbw (g gβ Λ x₀ x₂ w : K)
    (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    let rules := (quantumLieB1 g gβ Λ x₀ x₂ w).rules
    LinearIndependent K (WeightedSupport.orderedWord rules) ∧
      Submodule.span K (Set.range (WeightedSupport.orderedWord rules)) = ⊤ := by
  let p := quantumLieB1 g gβ Λ x₀ x₂ w
  let B := p.pbwBasis (quantumLieB1_cubicCoherent g gβ Λ x₀ x₂ w hg hβ)
  have he : (B : _ → _) = WeightedSupport.orderedWord p.rules := funext fun word =>
    p.pbwBasis_apply (quantumLieB1_cubicCoherent g gβ Λ x₀ x₂ w hg hβ) word
  change LinearIndependent K (WeightedSupport.orderedWord p.rules) ∧
    Submodule.span K (Set.range (WeightedSupport.orderedWord p.rules)) = ⊤
  rw [← he]
  exact ⟨B.linearIndependent, B.span_eq⟩

theorem quantumLieB2_pbw (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    let rules := (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).rules
    LinearIndependent K (WeightedSupport.orderedWord rules) ∧
      Submodule.span K (Set.range (WeightedSupport.orderedWord rules)) = ⊤ := by
  let p := quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w
  let B := p.pbwBasis (quantumLieB2_cubicCoherent g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w h₀₁ h₀₂ h₁₂)
  have he : (B : _ → _) = WeightedSupport.orderedWord p.rules := funext fun word =>
    p.pbwBasis_apply (quantumLieB2_cubicCoherent g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w h₀₁ h₀₂ h₁₂) word
  change LinearIndependent K (WeightedSupport.orderedWord p.rules) ∧
    Submodule.span K (Set.range (WeightedSupport.orderedWord p.rules)) = ⊤
  rw [← he]
  exact ⟨B.linearIndependent, B.span_eq⟩

end DiffusionAlgebras.SquareParameters

namespace DiffusionAlgebras.AppendixB

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem interiorSource_counterexample_to_displayed_list :
    let p : Parameters (Fin 4) K := interiorSourceTable
    StochasticRates p ∧ LinearIndependent K p.orderedWord ∧
      Submodule.span K (Set.range p.orderedWord) = ⊤ ∧
      ∀ q r, StochasticRates q → DisplayedCase r → SourceSpecialization q r →
        ∀ e : Equiv.Perm (Fin 4), ¬ SamePresentation (relabel p e) q := by
  have hS : StochasticRates (interiorSourceTable : Parameters (Fin 4) K) :=
    interiorSourceTable_admissible.1
  exact ⟨hS, interiorSource_orderedWords_linearIndependent,
    interiorSourceTable.orderedWords_span_top hS.forwardNonzero,
    fun q r hq hr hqr e => interiorSource_not_specialization q r hq hr hqr e⟩

end DiffusionAlgebras.AppendixB
