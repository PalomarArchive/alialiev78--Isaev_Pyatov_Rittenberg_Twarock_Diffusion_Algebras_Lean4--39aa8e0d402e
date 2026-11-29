module

public import DiffusionAlgebras.DefectAndBoundary

/-!
# The open-chain bra–ket ansatz

The left bra and right ket in (1.7)–(1.8) give a linear functional on
the coefficient algebra. Their two boundary identities give precisely
the contextual hypotheses for open-chain balance.
-/

@[expose] public section

namespace DiffusionAlgebras

variable {I K A M : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

open scoped BigOperators

/-- The matrix element `⟨bra| a |ket⟩` as a linear functional of `a`. -/
def braKetWeight (bra : M →ₗ[K] K) (ket : M) : A →ₗ[K] K where
  toFun a := bra (a • ket)
  map_add' a b := by rw [add_smul, map_add]
  map_smul' r a := by rw [smul_assoc, map_smul, RingHom.id_apply]

@[simp]
theorem braKetWeight_apply (bra : M →ₗ[K] K) (ket : M) (a : A) :
    braKetWeight bra ket a = bra (a • ket) :=
  rfl

/-- The two operator identities of (1.8) hold in every left and right
context needed for the word weights (1.7). -/
theorem braKetWeight_boundary_contexts [Fintype I]
    (left right : I → I → K) (D X : I → A) (bra : M →ₗ[K] K) (ket : M)
    (hleft : ∀ a v, bra (((∑ z, left z a • D z) + X a) • v) = 0)
    (hright : ∀ a, ((∑ z, right z a • D z) - X a) • ket = 0) :
    (∀ a v, braKetWeight bra ket (((∑ z, left z a • D z) + X a) * v) = 0) ∧
    (∀ a v, braKetWeight bra ket (v * ((∑ z, right z a • D z) - X a)) = 0) := by
  constructor
  · intro a v
    rw [braKetWeight_apply, mul_smul]
    exact hleft a (v • ket)
  · intro a v
    rw [braKetWeight_apply, mul_smul, hright a, smul_zero, map_zero]

/-- The bra–ket weights of (1.7) solve the open-chain stationary balance
equations under (1.2) and (1.8). -/
theorem braKet_open_balance [NeZero (2 : K)] [Fintype I]
    (g left right : I → I → K) (D X : I → A) (bra : M →ₗ[K] K) (ket : M)
    (hrel : AuxiliaryMatrixRelations g D X)
    (hleft : ∀ a v, bra (((∑ z, left z a • D z) + X a) • v) = 0)
    (hright : ∀ a, ((∑ z, right z a • D z) - X a) • ket = 0)
    (a b : I) (middle : List I) :
    bulkBalance g D (braKetWeight bra ket) 1 (a :: middle ++ [b]) -
      (∑ z, left z a * bra (wordProduct D (z :: middle ++ [b]) • ket)) -
      (∑ z, right z b * bra (wordProduct D (a :: middle ++ [z]) • ket)) = 0 := by
  obtain ⟨hl, hr⟩ := braKetWeight_boundary_contexts left right D X bra ket hleft hright
  simpa only [braKetWeight_apply] using
    auxiliaryMatrix_open_balance g left right D X (braKetWeight bra ket) hrel hl hr a b middle

end DiffusionAlgebras
