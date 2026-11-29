module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar representations and matrix-product balance

For Isaev, Pyatov and Rittenberg, *Diffusion algebras*, this module treats
the scalar representations (A.1)–(A.4) and the finite chains of §1.
A trace is represented by a cyclic linear functional on the coefficient
algebra. The finite-chain balance theorems concern unnormalized weights.
-/

@[expose] public section

namespace DiffusionAlgebras

section Scalars

variable {I K : Type*} [Field K]

/-- The antisymmetric part of the bulk rates in Appendix A. -/
def rateDifference (g : I → I → K) (i j : I) : K := g i j - g j i

/--
The rate differences are potential differences exactly when the sum around
each triangle through a fixed root is zero.
-/
theorem exists_ratePotential_iff_triangle (g : I → I → K) (root : I) :
    (∃ f : I → K, ∀ i j, rateDifference g i j = f j - f i) ↔
      ∀ i j, rateDifference g root i + rateDifference g i j +
        rateDifference g j root = 0 := by
  constructor
  · rintro ⟨f, hf⟩ i j
    rw [hf root i, hf i j, hf j root]
    ring
  · intro h
    refine ⟨rateDifference g root, fun i j => ?_⟩
    have h' := h i j
    unfold rateDifference at h' ⊢
    linear_combination h'

/-- A nonvanishing rate potential gives the scalar representation (D_i=x_i/f_i). -/
theorem scalar_diffusion_relation (g : I → I → K) (x f : I → K)
    (hf : ∀ i, f i ≠ 0) (hpot : ∀ i j, rateDifference g i j = f j - f i)
    (i j : I) :
    g i j * ((x i / f i) * (x j / f j)) - g j i * ((x j / f j) * (x i / f i)) =
      x j * (x i / f i) - x i * (x j / f j) := by
  have h := hpot i j
  unfold rateDifference at h
  apply mul_left_cancel₀ (mul_ne_zero (hf i) (hf j))
  calc
    _ = (g i j - g j i) * (x i * x j) := by
      field_simp [hf i, hf j]
    _ = (f j - f i) * (x i * x j) := by rw [h]
    _ = _ := by
      field_simp [hf i, hf j]

/-- The three potentials in (A.4), including the free parameter (f_0). -/
def appendixAPotential (g : Fin 3 → Fin 3 → K) (f₀ : K) (i : Fin 3) : K :=
  f₀ + rateDifference g 0 i

/-- Condition (A.2) gives all three potential differences from (A.4). -/
theorem appendixAPotential_spec (g : Fin 3 → Fin 3 → K) (f₀ : K)
    (hcycle : g 0 1 - g 1 0 + g 1 2 - g 2 1 + g 2 0 - g 0 2 = 0) (i j : Fin 3) :
    rateDifference g i j = appendixAPotential g f₀ j - appendixAPotential g f₀ i := by
  have indices (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
    fin_cases k <;> decide
  rcases indices i with rfl | rfl | rfl <;> rcases indices j with rfl | rfl | rfl <;>
    unfold appendixAPotential rateDifference <;>
    first | ring1 | linear_combination hcycle | linear_combination -hcycle

/-- Over an infinite field the free parameter in (A.4) can avoid all zero denominators. -/
theorem exists_appendixAPotential_nonzero [Infinite K] (g : Fin 3 → Fin 3 → K) :
    ∃ f₀, ∀ i, appendixAPotential g f₀ i ≠ 0 := by
  obtain ⟨f₀, h⟩ := (Set.finite_range (fun i : Fin 3 => -rateDifference g 0 i)).exists_notMem
  refine ⟨f₀, fun i hi => h ?_⟩
  refine ⟨i, ?_⟩
  unfold appendixAPotential at hi
  linear_combination -hi

/-- Equations (A.1)–(A.4), with all three denominators required to be nonzero. -/
theorem appendixA_scalar_representation (g : Fin 3 → Fin 3 → K) (x : Fin 3 → K)
    (f₀ : K) (hcycle : g 0 1 - g 1 0 + g 1 2 - g 2 1 + g 2 0 - g 0 2 = 0)
    (hf : ∀ i, appendixAPotential g f₀ i ≠ 0) (i j : Fin 3) :
    let D k := x k / appendixAPotential g f₀ k
    g i j * (D i * D j) - g j i * (D j * D i) = x j * D i - x i * D j :=
  scalar_diffusion_relation g x (appendixAPotential g f₀) hf
    (appendixAPotential_spec g f₀ hcycle) i j

/-- Scalar matrix-product weights are constant on each fixed-multiplicity sector. -/
theorem scalar_wordWeight_perm (D : I → K) {u v : List I} (hperm : u.Perm v) :
    (u.map D).prod = (v.map D).prod :=
  (hperm.map D).prod_eq

end Scalars

section MatrixProduct

variable {I K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- The word product in the order of the chain sites. -/
def wordProduct (D : I → A) (word : List I) : A := (word.map D).prod

/-- The quadratic–linear relations (1.11) in a coefficient algebra. -/
def MatrixProductRelations (g : I → I → K) (x : I → K) (D : I → A) : Prop :=
  ∀ a b, g a b • (D a * D b) - g b a • (D b * D a) = x b • D a - x a • D b

/-- Total outgoing minus incoming weight across nearest-neighbor bonds of a line. -/
def bulkBalance (g : I → I → K) (D : I → A) (weight : A →ₗ[K] K) :
    A → List I → K
  | initial, a :: b :: tail =>
      g a b * weight (initial * (D a * D b) * wordProduct D tail) -
        g b a * weight (initial * (D b * D a) * wordProduct D tail) +
        bulkBalance g D weight (initial * D a) (b :: tail)
  | _, _ => 0

/-- The current at the first site, using the product with that site omitted. -/
def firstCurrent (x : I → K) (D : I → A) (weight : A →ₗ[K] K) :
    A → List I → K
  | initial, a :: tail => x a * weight (initial * wordProduct D tail)
  | _, [] => 0

/-- The current at the last site, using the product with that site omitted. -/
def lastCurrent (x : I → K) (D : I → A) (weight : A →ₗ[K] K) :
    A → List I → K
  | initial, [a] => x a * weight initial
  | initial, a :: b :: tail => lastCurrent x D weight (initial * D a) (b :: tail)
  | _, [] => 0

/-- The difference of the local exchange weights is a current difference. -/
theorem matrixProduct_local_balance (g : I → I → K) (x : I → K) (D : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixProductRelations g x D)
    (initial suffix : A) (a b : I) :
    g a b * weight (initial * (D a * D b) * suffix) -
      g b a * weight (initial * (D b * D a) * suffix) =
        x b * weight (initial * D a * suffix) - x a * weight (initial * D b * suffix) := by
  have h := congrArg (fun z => weight (initial * z * suffix)) (hrel a b)
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]
    using h

/-- The local current differences telescope along any finite line. -/
theorem matrixProduct_bulk_balance (g : I → I → K) (x : I → K) (D : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixProductRelations g x D)
    (initial : A) (word : List I) :
    bulkBalance g D weight initial word =
      lastCurrent x D weight initial word - firstCurrent x D weight initial word := by
  induction word generalizing initial with
  | nil => simp [bulkBalance, lastCurrent, firstCurrent]
  | cons a tail ih =>
    cases tail with
    | nil => simp [bulkBalance, lastCurrent, firstCurrent, wordProduct]
    | cons b tail =>
      rw [bulkBalance, matrixProduct_local_balance g x D weight hrel, ih]
      simp only [lastCurrent, firstCurrent, wordProduct, List.map_cons, List.prod_cons, mul_assoc]
      ring

/-- A word ending in (a) has right current (x_a) times the weight with (a) omitted. -/
theorem lastCurrent_append_singleton (x : I → K) (D : I → A) (weight : A →ₗ[K] K)
    (initial : A) (word : List I) (a : I) :
    lastCurrent x D weight initial (word ++ [a]) = x a * weight (initial * wordProduct D word) := by
  induction word generalizing initial with
  | nil => simp [lastCurrent, wordProduct]
  | cons b tail ih =>
    cases tail with
    | nil => simp [lastCurrent, wordProduct]
    | cons c tail =>
      simpa only [List.cons_append, lastCurrent, wordProduct, List.map_cons, List.prod_cons,
        mul_assoc] using ih (initial * D b)

/-- The trace weights (1.3) satisfy the periodic balance equations for each word of length ≥ 2. -/
theorem matrixProduct_periodic_balance (g : I → I → K) (x : I → K) (D : I → A)
    (trace : A →ₗ[K] K) (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (hrel : MatrixProductRelations g x D) (a b : I) (middle : List I) :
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
  have hwrap := matrixProduct_local_balance g x D trace hrel 1 (wordProduct D middle) b a
  simp only [one_mul] at hwrap
  rw [hwrap, matrixProduct_bulk_balance g x D trace hrel]
  change lastCurrent x D trace 1 ((a :: middle) ++ [b]) -
    firstCurrent x D trace 1 (a :: middle ++ [b]) + _ = 0
  rw [lastCurrent_append_singleton]
  simp only [List.cons_append, firstCurrent, wordProduct, List.map_cons, List.map_append,
    List.prod_cons, List.prod_append, List.map_nil, List.prod_nil, one_mul, mul_one]
  rw [hcyc ((middle.map D).prod) (D b)]
  ring

open scoped BigOperators

/--
The weights (1.7) satisfy the open-chain balance equations under the
boundary identities (1.12). The intensities `left z a` and `right z a`
are indexed by the old and new labels and include their diagonal entries.
The functional hypotheses apply the left and right boundary identities
in the corresponding word-product contexts.
-/
theorem matrixProduct_open_balance [Fintype I]
    (g left right : I → I → K) (x : I → K) (D : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixProductRelations g x D)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + x a • (1 : A)) * v) = 0)
    (hright : ∀ a v, weight (v * ((∑ z, right z a • D z) - x a • (1 : A))) = 0)
    (a b : I) (middle : List I) :
    bulkBalance g D weight 1 (a :: middle ++ [b]) -
      (∑ z, left z a * weight (wordProduct D (z :: middle ++ [b]))) -
      (∑ z, right z b * weight (wordProduct D (a :: middle ++ [z]))) = 0 := by
  have hL :
      (∑ z, left z a * weight (wordProduct D (z :: middle ++ [b]))) +
        x a * weight (wordProduct D (middle ++ [b])) = 0 := by
    simpa only [wordProduct, List.cons_append, List.map_cons, List.prod_cons,
      add_mul, Finset.sum_mul, smul_mul_assoc, one_mul, map_add, map_sum, map_smul,
      smul_eq_mul] using hleft a (wordProduct D (middle ++ [b]))
  have hR :
      (∑ z, right z b * weight (wordProduct D (a :: middle ++ [z]))) -
        x b * weight (wordProduct D (a :: middle)) = 0 := by
    simpa only [wordProduct, List.cons_append, List.map_cons, List.prod_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_assoc, mul_sub,
      Finset.mul_sum, mul_smul_comm, mul_one, map_sub, map_sum, map_smul, smul_eq_mul]
      using hright b (wordProduct D (a :: middle))
  rw [matrixProduct_bulk_balance g x D weight hrel]
  change lastCurrent x D weight 1 ((a :: middle) ++ [b]) -
    firstCurrent x D weight 1 (a :: middle ++ [b]) - _ - _ = 0
  rw [lastCurrent_append_singleton]
  simp only [List.cons_append, firstCurrent, one_mul]
  simp only [List.cons_append] at hL hR
  linear_combination -hL - hR

end MatrixProduct

end DiffusionAlgebras
