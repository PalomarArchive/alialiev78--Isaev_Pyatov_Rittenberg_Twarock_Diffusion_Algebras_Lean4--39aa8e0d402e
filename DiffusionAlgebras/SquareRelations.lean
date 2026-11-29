module

public import DiffusionAlgebras.SquareRates
public import DiffusionAlgebras.WeightedPresentation
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Logic.Equiv.Basic

/-! The weighted rewrite presentation expressed as equations (5.1) and (5.2). -/

@[expose] public section

namespace DiffusionAlgebras.SquareParameters

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Generator images compatible with the finite weighted replacement rules. -/
abbrev SatisfiesSquareRules (q : SquareParameters K) (d : Fin 3 → A) : Prop :=
  WeightedSupport.SatisfiesRules q.rules d

private theorem ascending_pair (a b : Fin 3) (h : a < b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) :=
  (by decide : ∀ a b : Fin 3, a < b →
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2)) a b h

private theorem orient_equation (f rev xi xj sq : K) (hf : f ≠ 0)
    (uv vu u v z : A) :
    f • uv - rev • vu + (-(f * sq)) • z = xj • u - xi • v ↔
      uv = (rev / f) • vu + (xj / f) • u + (-xi / f) • v + sq • z := by
  have scale (u v : A) : f • u = f • v ↔ u = v := by
    constructor
    · intro h
      simpa only [smul_smul, inv_mul_cancel₀ hf, one_smul] using
        congrArg (fun a : A => f⁻¹ • a) h
    · exact congrArg (fun a : A => f • a)
  rw [← scale uv]
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hf]
  constructor
  · intro h
    calc
      f • uv = (f • uv - rev • vu + (-(f * sq)) • z) + rev • vu + (f * sq) • z := by
        module
      _ = _ := by rw [h]; module
  · intro h
    rw [h]
    module

private theorem pair01_equivalent (q : SquareParameters K)
    (hf : q.base.g 0 1 ≠ 0) (d : Fin 3 → A) :
    q.base.g 0 1 • (d 0 * d 1) - q.base.g 1 0 • (d 1 * d 0) =
      q.base.x 1 • d 0 - q.base.x 0 • d 1 ↔
      d 0 * d 1 = (q.rules 0 1).eval (fun w => (w.map d).prod) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simpa [rules, rule, PairRule.ofRates, WeightedSupport.eval, h12, add_assoc] using
    orient_equation (q.base.g 0 1) (q.base.g 1 0) (q.base.x 0) (q.base.x 1)
      0 hf (d 0 * d 1) (d 1 * d 0) (d 0) (d 1) (d 1 * d 1)

private theorem pair02_equivalent (q : SquareParameters K)
    (hf : q.base.g 0 2 ≠ 0) (d : Fin 3 → A) :
    q.base.g 0 2 • (d 0 * d 2) - q.base.g 2 0 • (d 2 * d 0) +
      (-(q.base.g 0 2 * q.square)) • (d 1 * d 1) =
      q.base.x 2 • d 0 - q.base.x 0 • d 2 ↔
      d 0 * d 2 = (q.rules 0 2).eval (fun w => (w.map d).prod) := by
  simpa [rules, rule, PairRule.ofRates, WeightedSupport.eval, add_assoc] using
    orient_equation (q.base.g 0 2) (q.base.g 2 0) (q.base.x 0) (q.base.x 2)
      q.square hf (d 0 * d 2) (d 2 * d 0) (d 0) (d 2) (d 1 * d 1)

private theorem pair12_equivalent (q : SquareParameters K)
    (hf : q.base.g 1 2 ≠ 0) (d : Fin 3 → A) :
    q.base.g 1 2 • (d 1 * d 2) - q.base.g 2 1 • (d 2 * d 1) =
      q.base.x 2 • d 1 - q.base.x 1 • d 2 ↔
      d 1 * d 2 = (q.rules 1 2).eval (fun w => (w.map d).prod) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simpa [rules, rule, PairRule.ofRates, WeightedSupport.eval, h10, add_assoc] using
    orient_equation (q.base.g 1 2) (q.base.g 2 1) (q.base.x 1) (q.base.x 2)
      0 hf (d 1 * d 2) (d 2 * d 1) (d 1) (d 2) (d 1 * d 1)

/-- Under the forward nonvanishing assumptions the three oriented rules
are exactly the original three equations with the extra squared term on
the left of the 02-equation. -/
theorem satisfiesSquareRules_iff_equations (q : SquareParameters K)
    (hf : q.base.ForwardNonzero) (d : Fin 3 → A) :
    q.SatisfiesSquareRules d ↔
      (q.base.g 0 1 • (d 0 * d 1) - q.base.g 1 0 • (d 1 * d 0) =
        q.base.x 1 • d 0 - q.base.x 0 • d 1) ∧
      (q.base.g 0 2 • (d 0 * d 2) - q.base.g 2 0 • (d 2 * d 0) +
        (-(q.base.g 0 2 * q.square)) • (d 1 * d 1) =
        q.base.x 2 • d 0 - q.base.x 0 • d 2) ∧
      (q.base.g 1 2 • (d 1 * d 2) - q.base.g 2 1 • (d 2 * d 1) =
        q.base.x 2 • d 1 - q.base.x 1 • d 2) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  rw [pair01_equivalent q (hf 0 1 h01), pair02_equivalent q (hf 0 2 h02),
    pair12_equivalent q (hf 1 2 h12)]
  constructor
  · intro h
    exact ⟨h 0 1 h01, h 0 2 h02, h 1 2 h12⟩
  · rintro ⟨e01, e02, e12⟩ a b hab
    rcases ascending_pair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e01
    · exact e02
    · exact e12

/-- The three unnormalized relations in (5.1). -/
def QuantumLieB1Equations (g gβ Λ x₀ x₂ w : K) (d : Fin 3 → A) : Prop :=
  (gβ • (d 0 * d 1) - (gβ - Λ) • (d 1 * d 0) = (-x₀) • d 1) ∧
  (g • (d 0 * d 2) - (g - Λ) • (d 2 * d 0) + w • (d 1 * d 1) =
    x₂ • d 0 - x₀ • d 2) ∧
  (gβ • (d 1 * d 2) - (gβ - Λ) • (d 2 * d 1) = x₂ • d 1)

/-- The rewrite presentation for B(1) imposes precisely (5.1). -/
theorem quantumLieB1_rules_iff (g gβ Λ x₀ x₂ w : K) (hg : g ≠ 0) (hβ : gβ ≠ 0)
    (d : Fin 3 → A) :
    (quantumLieB1 g gβ Λ x₀ x₂ w).SatisfiesSquareRules d ↔
      QuantumLieB1Equations g gβ Λ x₀ x₂ w d := by
  have hf : (quantumLieB1 g gβ Λ x₀ x₂ w).base.ForwardNonzero := by
    intro a b hab
    rcases ascending_pair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hβ
    · exact hg
    · exact hβ
  simpa [QuantumLieB1Equations, quantumLieB1, ofTriangle, quantumLieB1Triangle, neg_div,
    mul_div_cancel₀ _ hg] using
    (quantumLieB1 g gβ Λ x₀ x₂ w).satisfiesSquareRules_iff_equations hf d

/-- The three unnormalized relations in (5.2). -/
def QuantumLieB2Equations (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K) (d : Fin 3 → A) : Prop :=
  (g₀₁ • (d 0 * d 1) = (-x₀) • d 1) ∧
  (g₀₂ • (d 0 * d 2) - g₂₀ • (d 2 * d 0) + w • (d 1 * d 1) =
    x₂ • d 0 - x₀ • d 2) ∧
  (g₁₂ • (d 1 * d 2) = x₂ • d 1)

/-- The rewrite presentation for B(2) imposes precisely (5.2). -/
theorem quantumLieB2_rules_iff (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) (d : Fin 3 → A) :
    (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).SatisfiesSquareRules d ↔
      QuantumLieB2Equations g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w d := by
  have hf : (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).base.ForwardNonzero := by
    intro a b hab
    rcases ascending_pair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₀₁
    · exact h₀₂
    · exact h₁₂
  simpa [QuantumLieB2Equations, quantumLieB2, ofTriangle, quantumLieB2Triangle, neg_div,
    mul_div_cancel₀ _ h₀₂] using
    (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).satisfiesSquareRules_iff_equations hf d

/-- The canonical images in the weighted quotient obey the defining
rewrite rules. -/
theorem satisfiesSquareRules_generator (q : SquareParameters K) :
    q.SatisfiesSquareRules (WeightedSupport.generator q.rules) :=
  WeightedSupport.satisfiesRules_generator q.rules

/-- The generators of the B(1) quotient satisfy the three equations (5.1). -/
theorem quantumLieB1_generator_equations (g gβ Λ x₀ x₂ w : K)
    (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    QuantumLieB1Equations g gβ Λ x₀ x₂ w
      (WeightedSupport.generator (quantumLieB1 g gβ Λ x₀ x₂ w).rules) :=
  (quantumLieB1_rules_iff g gβ Λ x₀ x₂ w hg hβ _).mp
    (satisfiesSquareRules_generator _)

/-- The generators of the B(2) quotient satisfy the three equations (5.2). -/
theorem quantumLieB2_generator_equations (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    QuantumLieB2Equations g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w
      (WeightedSupport.generator (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).rules) :=
  (quantumLieB2_rules_iff g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w h₀₁ h₀₂ h₁₂ _).mp
    (satisfiesSquareRules_generator _)

/-- Maps from the algebra in (5.1) correspond to solutions of its three equations. -/
noncomputable def quantumLieB1_representationEquiv (g gβ Λ x₀ x₂ w : K)
    (hg : g ≠ 0) (hβ : gβ ≠ 0) :
    (WeightedSupport.Presented (quantumLieB1 g gβ Λ x₀ x₂ w).rules →ₐ[K] A) ≃
      {d : Fin 3 → A // QuantumLieB1Equations g gβ Λ x₀ x₂ w d} :=
  (WeightedSupport.representationEquiv _).trans
    (Equiv.subtypeEquivRight (quantumLieB1_rules_iff g gβ Λ x₀ x₂ w hg hβ))

/-- Maps from the algebra in (5.2) correspond to solutions of its three equations. -/
noncomputable def quantumLieB2_representationEquiv (g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w : K)
    (h₀₁ : g₀₁ ≠ 0) (h₀₂ : g₀₂ ≠ 0) (h₁₂ : g₁₂ ≠ 0) :
    (WeightedSupport.Presented (quantumLieB2 g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w).rules →ₐ[K] A) ≃
      {d : Fin 3 → A // QuantumLieB2Equations g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w d} :=
  (WeightedSupport.representationEquiv _).trans
    (Equiv.subtypeEquivRight (quantumLieB2_rules_iff g₀₁ g₀₂ g₁₂ g₂₀ x₀ x₂ w h₀₁ h₀₂ h₁₂))

end DiffusionAlgebras.SquareParameters
