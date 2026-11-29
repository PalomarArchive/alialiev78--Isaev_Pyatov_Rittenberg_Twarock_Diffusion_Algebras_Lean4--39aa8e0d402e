module

public import DiffusionAlgebras.Examples
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Auxiliary matrices and boundary rates

The general matrix-product ansatz (1.2) has noncentral current matrices.
Its local identities imply the ring and open-chain balances (1.3) and
(1.7)–(1.8) by telescoping. The scalar specialization gives (1.11),
and the intensity-matrix condition (1.6) forces a zero sum of sources
in any nontrivial boundary functional satisfying (1.12).
-/

@[expose] public section

namespace DiffusionAlgebras

section MatrixCurrents

variable {I K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The two identities of (1.2), with their anticommutators expanded. -/
def AuxiliaryMatrixRelations (g : I → I → K) (D X : I → A) : Prop :=
  ∀ a b,
    g a b • (D a * D b) - g b a • (D b * D a) =
      (1 / 2 : K) • (X b * D a + D a * X b) -
        (1 / 2 : K) • (X a * D b + D b * X a) ∧
    D a * X b - X b * D a = -(D b * X a - X a * D b)

/-- The form of the local exchange identity that telescopes along
the chain, retaining the position of each noncentral current matrix. -/
def MatrixCurrentRelations (g : I → I → K) (D X : I → A) : Prop :=
  ∀ a b, g a b • (D a * D b) - g b a • (D b * D a) = D a * X b - X a * D b

theorem AuxiliaryMatrixRelations.current_relations [NeZero (2 : K)]
    {g : I → I → K} {D X : I → A} (h : AuxiliaryMatrixRelations g D X) :
    MatrixCurrentRelations g D X := by
  intro a b
  obtain ⟨hr, hc⟩ := h a b
  rw [hr]
  have hs : X b * D a - D b * X a = D a * X b - X a * D b := by
    have hz : D a * X b - X b * D a + (D b * X a - X a * D b) = 0 := by
      rw [hc, neg_add_cancel]
    calc
      _ = D a * X b - X a * D b -
          (D a * X b - X b * D a + (D b * X a - X a * D b)) := by abel
      _ = _ := by rw [hz, sub_zero]
  calc
    _ = (1 / 2 : K) • ((X b * D a - D b * X a) + (D a * X b - X a * D b)) := by
      module
    _ = D a * X b - X a * D b := by
      rw [hs, ← two_smul K, smul_smul]
      have heq : (1 / 2 : K) * 2 = 1 := by
        exact one_div_mul_cancel (NeZero.ne 2)
      rw [heq, one_smul]

/-- For the scalar ansatz (1.9) with a unit on the generators (1.10),
the general relations (1.2) and the scalar relations (1.11) are equivalent. -/
theorem auxiliaryMatrixRelations_scalarUnit_iff [NeZero (2 : K)]
    (g : I → I → K) (x : I → K) (D : I → A) (e : A)
    (hunit : ∀ a, e * D a = D a ∧ D a * e = D a) :
    AuxiliaryMatrixRelations g D (fun a => x a • e) ↔ MatrixProductRelations g x D := by
  constructor
  · intro h a b
    simpa only [mul_smul_comm, smul_mul_assoc, (hunit a).2, (hunit b).1] using
      h.current_relations a b
  · intro h a b
    obtain ⟨hal, har⟩ := hunit a
    obtain ⟨hbl, hbr⟩ := hunit b
    refine ⟨?_, by simp only [mul_smul_comm, smul_mul_assoc, hal, har, hbl, hbr,
      sub_self, neg_zero]⟩
    rw [h a b]
    simp only [mul_smul_comm, smul_mul_assoc, hal, har, hbl, hbr, ← two_smul K, smul_smul]
    have heq (z : K) : (2 : K)⁻¹ * (2 * z) = z := by
      rw [← mul_assoc, inv_mul_cancel₀ (NeZero.ne 2), one_mul]
    simp only [one_div, heq]

/-- The special case of (1.9) in a unital coefficient algebra. -/
theorem auxiliaryMatrixRelations_scalar_iff [NeZero (2 : K)]
    (g : I → I → K) (x : I → K) (D : I → A) :
    AuxiliaryMatrixRelations g D (fun a => x a • (1 : A)) ↔ MatrixProductRelations g x D :=
  auxiliaryMatrixRelations_scalarUnit_iff g x D 1 (fun a => ⟨one_mul (D a), mul_one (D a)⟩)

/-- The current at the first site of the word with its auxiliary matrix
inserted in that position. -/
def firstMatrixCurrent (D X : I → A) (weight : A →ₗ[K] K) : A → List I → K
  | initial, a :: tail => weight (initial * X a * wordProduct D tail)
  | _, [] => 0

/-- The current at the last site of the word with its auxiliary matrix
inserted in that position. -/
def lastMatrixCurrent (D X : I → A) (weight : A →ₗ[K] K) : A → List I → K
  | initial, [a] => weight (initial * X a)
  | initial, a :: b :: tail => lastMatrixCurrent D X weight (initial * D a) (b :: tail)
  | _, [] => 0

theorem matrixCurrent_local_balance (g : I → I → K) (D X : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixCurrentRelations g D X)
    (initial suffix : A) (a b : I) :
    g a b * weight (initial * (D a * D b) * suffix) -
      g b a * weight (initial * (D b * D a) * suffix) =
        weight (initial * (D a * X b) * suffix) -
          weight (initial * (X a * D b) * suffix) := by
  have h := congrArg (fun z => weight (initial * z * suffix)) (hrel a b)
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]
    using h

theorem matrixCurrent_bulk_balance (g : I → I → K) (D X : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixCurrentRelations g D X)
    (initial : A) (word : List I) :
    bulkBalance g D weight initial word =
      lastMatrixCurrent D X weight initial word - firstMatrixCurrent D X weight initial word := by
  induction word generalizing initial with
  | nil => simp [bulkBalance, lastMatrixCurrent, firstMatrixCurrent]
  | cons a tail ih =>
    cases tail with
    | nil => simp [bulkBalance, lastMatrixCurrent, firstMatrixCurrent, wordProduct]
    | cons b tail =>
      rw [bulkBalance, matrixCurrent_local_balance g D X weight hrel, ih]
      simp only [lastMatrixCurrent, firstMatrixCurrent, wordProduct, List.map_cons,
        List.prod_cons, mul_assoc]
      ring

theorem lastMatrixCurrent_append_singleton (D X : I → A) (weight : A →ₗ[K] K)
    (initial : A) (word : List I) (a : I) :
    lastMatrixCurrent D X weight initial (word ++ [a]) =
      weight (initial * wordProduct D word * X a) := by
  induction word generalizing initial with
  | nil => simp [lastMatrixCurrent, wordProduct]
  | cons b tail ih =>
    cases tail with
    | nil => simp [lastMatrixCurrent, wordProduct]
    | cons c tail =>
      simpa only [List.cons_append, lastMatrixCurrent, wordProduct, List.map_cons,
        List.prod_cons, mul_assoc] using ih (initial * D b)

/-- The unnormalized ring weights (1.3) satisfy balance under (1.2),
without centrality of the auxiliary matrices. -/
theorem auxiliaryMatrix_periodic_balance [NeZero (2 : K)] (g : I → I → K) (D X : I → A)
    (trace : A →ₗ[K] K) (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (hrel : AuxiliaryMatrixRelations g D X) (a b : I) (middle : List I) :
    bulkBalance g D trace 1 (a :: middle ++ [b]) +
      (g b a * trace (wordProduct D (a :: middle ++ [b])) -
        g a b * trace (wordProduct D (b :: middle ++ [a]))) = 0 := by
  have rotate (c d : I) :
      trace (wordProduct D (c :: middle ++ [d])) =
        trace ((D d * D c) * wordProduct D middle) := by
    simp only [wordProduct, List.cons_append, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [← mul_assoc, hcyc (D c * (middle.map D).prod) (D d), ← mul_assoc]
  rw [rotate a b, rotate b a]
  have hwrap := matrixCurrent_local_balance g D X trace hrel.current_relations
    1 (wordProduct D middle) b a
  simp only [one_mul] at hwrap
  rw [hwrap, matrixCurrent_bulk_balance g D X trace hrel.current_relations]
  change lastMatrixCurrent D X trace 1 ((a :: middle) ++ [b]) -
    firstMatrixCurrent D X trace 1 (a :: middle ++ [b]) + _ = 0
  rw [lastMatrixCurrent_append_singleton]
  simp only [List.cons_append, firstMatrixCurrent, wordProduct, List.map_cons, List.map_append,
    List.prod_cons, List.prod_append, List.map_nil, List.prod_nil, one_mul, mul_one, mul_assoc]
  have hleft : trace (X a * ((middle.map D).prod * D b)) =
      trace (D b * (X a * (middle.map D).prod)) := by
    rw [← mul_assoc, hcyc (X a * (middle.map D).prod) (D b)]
  have hright : trace (D a * ((middle.map D).prod * X b)) =
      trace (X b * (D a * (middle.map D).prod)) := by
    rw [← mul_assoc, hcyc (D a * (middle.map D).prod) (X b)]
  rw [hleft, hright]
  ring

open scoped BigOperators

/-- The unnormalized open-chain weights (1.7) satisfy balance when
the auxiliary matrices obey (1.2) and both boundary identities (1.8)
hold in all multiplication contexts. -/
theorem auxiliaryMatrix_open_balance [NeZero (2 : K)] [Fintype I]
    (g left right : I → I → K) (D X : I → A) (weight : A →ₗ[K] K)
    (hrel : AuxiliaryMatrixRelations g D X)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + X a) * v) = 0)
    (hright : ∀ a v, weight (v * ((∑ z, right z a • D z) - X a)) = 0)
    (a b : I) (middle : List I) :
    bulkBalance g D weight 1 (a :: middle ++ [b]) -
      (∑ z, left z a * weight (wordProduct D (z :: middle ++ [b]))) -
      (∑ z, right z b * weight (wordProduct D (a :: middle ++ [z]))) = 0 := by
  have hL :
      (∑ z, left z a * weight (wordProduct D (z :: middle ++ [b]))) +
        weight (X a * wordProduct D (middle ++ [b])) = 0 := by
    simpa only [wordProduct, List.cons_append, List.map_cons, List.prod_cons,
      add_mul, Finset.sum_mul, smul_mul_assoc, map_add, map_sum, map_smul, smul_eq_mul]
      using hleft a (wordProduct D (middle ++ [b]))
  have hR :
      (∑ z, right z b * weight (wordProduct D (a :: middle ++ [z]))) -
        weight (wordProduct D (a :: middle) * X b) = 0 := by
    have hs (z : I) :
        wordProduct D (a :: middle) * D z = wordProduct D (a :: middle ++ [z]) := by
      simp [wordProduct, List.map_append, List.prod_append, mul_assoc]
    simpa only [mul_sub, Finset.mul_sum, mul_smul_comm, map_sub, map_sum, map_smul,
      smul_eq_mul, hs] using hright b (wordProduct D (a :: middle))
  rw [matrixCurrent_bulk_balance g D X weight hrel.current_relations]
  change lastMatrixCurrent D X weight 1 ((a :: middle) ++ [b]) -
    firstMatrixCurrent D X weight 1 (a :: middle ++ [b]) - _ - _ = 0
  rw [lastMatrixCurrent_append_singleton]
  simp only [List.cons_append, firstMatrixCurrent, one_mul] at hL hR ⊢
  linear_combination -hL - hR

/-- For a single site the independent left and right updates balance
using the boundary equations alone. -/
theorem auxiliaryMatrix_open_balance_singleton [Fintype I]
    (left right : I → I → K) (D X : I → A) (weight : A →ₗ[K] K)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + X a) * v) = 0)
    (hright : ∀ a v, weight (v * ((∑ z, right z a • D z) - X a)) = 0)
    (a : I) :
    (∑ z, left z a * weight (D z)) + (∑ z, right z a * weight (D z)) = 0 := by
  have hl := hleft a 1
  have hr := hright a 1
  simp only [mul_one, one_mul, map_add, map_sub, map_sum, map_smul, smul_eq_mul] at hl hr
  linear_combination hl + hr

/-- Summing a left boundary equation across the target indices cancels
the intensity terms and leaves the sum of the current matrices. -/
theorem boundary_sum_current [Fintype I] (left : I → I → K) (D X : I → A)
    (weight : A →ₗ[K] K)
    (hintensity : ∀ z, ∑ a, left z a = 0)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + X a) * v) = 0)
    (v : A) : weight ((∑ a, X a) * v) = 0 := by
  have hs : (∑ a, ∑ z, left z a • D z) = (0 : A) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hintensity, zero_smul, Finset.sum_const_zero]
  have h : weight ((∑ a, ((∑ z, left z a • D z) + X a)) * v) = 0 := by
    simp only [Finset.sum_mul, map_sum, hleft, Finset.sum_const_zero]
  rwa [Finset.sum_add_distrib, hs, zero_add] at h

/-- The rows of the left intensity matrix have sum zero by (1.6).
Under the scalar ansatz, any nonzero weight satisfying (1.12) forces
the source sum to vanish. -/
theorem scalar_boundary_sum_zero [Fintype I] (left : I → I → K) (x : I → K)
    (D : I → A) (weight : A →ₗ[K] K) (hintensity : ∀ z, ∑ a, left z a = 0)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + x a • (1 : A)) * v) = 0)
    {v : A} (hv : weight v ≠ 0) : ∑ a, x a = 0 := by
  have h := boundary_sum_current left D (fun a => x a • (1 : A)) weight hintensity hleft v
  simp only [← Finset.sum_smul, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hv

/-- The printed diagonal condition (1.6) implies that each row sums to zero. -/
theorem intensity_row_sum_zero [Fintype I] [DecidableEq I] (left : I → I → K)
    (hdiag : ∀ z, left z z = -(∑ a ∈ Finset.univ.erase z, left z a)) :
    ∀ z, ∑ a, left z a = 0 := by
  intro z
  rw [← Finset.sum_erase_add Finset.univ (left z) (Finset.mem_univ z), hdiag, add_neg_cancel]

/-- Direct consequence of the diagonal and left boundary formulas
(1.6), (1.12), with a nontrivial boundary weight. -/
theorem scalar_boundary_sum_zero_of_diagonal [Fintype I] [DecidableEq I]
    (left : I → I → K) (x : I → K) (D : I → A) (weight : A →ₗ[K] K)
    (hdiag : ∀ z, left z z = -(∑ a ∈ Finset.univ.erase z, left z a))
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + x a • (1 : A)) * v) = 0)
    {v : A} (hv : weight v ≠ 0) : ∑ a, x a = 0 :=
  scalar_boundary_sum_zero left x D weight (intensity_row_sum_zero left hdiag) hleft hv

end MatrixCurrents

end DiffusionAlgebras
