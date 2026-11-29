module

public import DiffusionAlgebras.Examples
public import DiffusionAlgebras.Presentation
public import DiffusionAlgebras.ThreeGenerators
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A and normalized matrix-product weights

We write the cubic residual in the commutator form of (A.5).
The term containing the third quadratic monomial in that equation is
`x₂ g₁₀ D₁D₀`, by expansion of the two reductions.
-/

@[expose] public section

namespace DiffusionAlgebras

private theorem normalizePair {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {forward reverse x y : K} {d e : A} (hn : forward ≠ 0)
    (h : forward • (d * e) - reverse • (e * d) = y • d - x • e) :
    d * e = (PairRule.ofRates forward reverse x y).swap • (e * d) +
      (PairRule.ofRates forward reverse x y).first • d +
      (PairRule.ofRates forward reverse x y).second • e := by
  calc
    d * e = forward⁻¹ • (forward • (d * e)) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by
      rw [sub_eq_iff_eq_add.mp h]
      simp only [PairRule.ofRates, div_eq_mul_inv]
      module

namespace Triangle

variable {K : Type*} [Field K]

/-- The cyclic sum of rate differences in (A.2). -/
def cycleDifference (t : Triangle K) : K := t.lambda01 + t.lambda12 - t.lambda02

variable {A : Type*} [Ring A] [Algebra K A]

/-- Equation (A.5), with the quadratic monomial at the third coefficient
read from the two cubic reductions. This identity follows in every
representation of (A.1). -/
theorem commutator_identity_A5 (t : Triangle K) (hf : t.ForwardNonzero) (d0 d1 d2 : A)
    (h01 : t.g01 • (d0 * d1) - t.g10 • (d1 * d0) = t.x1 • d0 - t.x0 • d1)
    (h02 : t.g02 • (d0 * d2) - t.g20 • (d2 * d0) = t.x2 • d0 - t.x0 • d2)
    (h12 : t.g12 • (d1 * d2) - t.g21 • (d2 * d1) = t.x2 • d1 - t.x1 • d2) :
    t.cycleDifference • ((t.x0 * t.g21) • (d2 * d1) + (t.x1 * t.g20) • (d2 * d0) +
      (t.x2 * t.g10) • (d1 * d0) + (t.x1 * t.x2) • d0 - (t.x0 * t.x1) • d2) +
      (t.x0 * t.g12 * t.g21) • (d1 * d2 - d2 * d1) +
      (t.x1 * t.g02 * t.g20) • (d2 * d0 - d0 * d2) +
      (t.x2 * t.g01 * t.g10) • (d0 * d1 - d1 * d0) = 0 := by
  have hl := CubicNormalForm.eval_left t.rule01 t.rule02 t.rule12 d0 d1 d2
    (normalizePair hf.1 h01) (normalizePair hf.2.1 h02) (normalizePair hf.2.2 h12)
  have hr := CubicNormalForm.eval_right t.rule01 t.rule02 t.rule12 d0 d1 d2
    (normalizePair hf.1 h01) (normalizePair hf.2.1 h02) (normalizePair hf.2.2 h12)
  change t.leftNormal.eval d0 d1 d2 = _ at hl
  change t.rightNormal.eval d0 d1 d2 = _ at hr
  have hcubic : t.leftNormal.c210 = t.rightNormal.c210 := by
    simp only [leftNormal, rightNormal, CubicNormalForm.left, CubicNormalForm.right]
    ring
  have hscaled : t.commonDenominator •
      (t.leftNormal.eval d0 d1 d2 - t.rightNormal.eval d0 d1 d2) = 0 := by
    rw [hl, hr, sub_self, smul_zero]
  obtain ⟨hc21, hc20, hc10, hc0, hc1, hc2⟩ := t.cleared_residual hf
  have hreduced : (-(t.x0 * t.g21 * (t.lambda02 - t.lambda01))) • (d2 * d1) +
      (t.x1 * t.g20 * (t.lambda12 + t.lambda01)) • (d2 * d0) +
      (-(t.x2 * t.g10 * (t.lambda02 - t.lambda12))) • (d1 * d0) +
      (t.x1 * t.x2 * (t.lambda12 + t.g01 - t.g02)) • d0 +
      (-(t.x0 * t.x2 * (t.g10 - t.g21))) • d1 +
      (-(t.x0 * t.x1 * (t.lambda01 + t.g12 - t.g02))) • d2 = 0 := by
    rw [← hc21, ← hc20, ← hc10, ← hc0, ← hc1, ← hc2]
    calc
      _ = t.commonDenominator •
          (t.leftNormal.eval d0 d1 d2 - t.rightNormal.eval d0 d1 d2) := by
        simp only [CubicNormalForm.eval, hcubic]
        module
      _ = 0 := hscaled
  have hcomm12 : t.g12 • (d1 * d2 - d2 * d1) =
      t.x2 • d1 - t.x1 • d2 - t.lambda12 • (d2 * d1) := by
    unfold lambda12
    calc
      _ = (t.g12 • (d1 * d2) - t.g21 • (d2 * d1)) -
          (t.g12 - t.g21) • (d2 * d1) := by module
      _ = _ := by rw [h12]
  have hcomm20 : t.g02 • (d2 * d0 - d0 * d2) =
      t.x0 • d2 - t.x2 • d0 + t.lambda02 • (d2 * d0) := by
    unfold lambda02
    calc
      _ = -(t.g02 • (d0 * d2) - t.g20 • (d2 * d0)) +
          (t.g02 - t.g20) • (d2 * d0) := by module
      _ = _ := by rw [h02]; module
  have hcomm01 : t.g01 • (d0 * d1 - d1 * d0) =
      t.x1 • d0 - t.x0 • d1 - t.lambda01 • (d1 * d0) := by
    unfold lambda01
    calc
      _ = (t.g01 • (d0 * d1) - t.g10 • (d1 * d0)) -
          (t.g01 - t.g10) • (d1 * d0) := by module
      _ = _ := by rw [h01]
  calc
    _ = t.cycleDifference • ((t.x0 * t.g21) • (d2 * d1) + (t.x1 * t.g20) • (d2 * d0) +
        (t.x2 * t.g10) • (d1 * d0) + (t.x1 * t.x2) • d0 - (t.x0 * t.x1) • d2) +
        (t.x0 * t.g21) • (t.g12 • (d1 * d2 - d2 * d1)) +
        (t.x1 * t.g20) • (t.g02 • (d2 * d0 - d0 * d2)) +
        (t.x2 * t.g10) • (t.g01 • (d0 * d1 - d1 * d0)) := by module
    _ = _ := by
      rw [hcomm12, hcomm20, hcomm01]
      unfold cycleDifference lambda01 lambda02 lambda12
      module
    _ = 0 := hreduced

/-- The equal-rate specialization (A.6) obeys the cycle equation (A.2). -/
theorem cycleDifference_eq_zero_of_typeAI (t : Triangle K) (h : t.TypeAI) :
    t.cycleDifference = 0 := by
  obtain ⟨h02, h12, h10, h20, h21⟩ := h
  simp [cycleDifference, lambda01, lambda02, lambda12, h02, h12, h10, h20, h21]

/-- The zero-reverse specialization (A.7) obeys the cycle equation (A.2). -/
theorem cycleDifference_eq_zero_of_typeAII (t : Triangle K) (h : t.TypeAII) :
    t.cycleDifference = 0 := by
  obtain ⟨h10, h20, h21, h02⟩ := h
  simp [cycleDifference, lambda01, lambda02, lambda12, h02, h10, h20, h21]

/-- In the order printed for (A.10), the B(3) rate table satisfies (A.2).
Its forward zero rates call for relabelling before invoking PBW. -/
theorem cycleDifference_eq_zero_of_A10 (x1 x2 g gγ delta : K) :
    (Triangle.mk 0 0 g gγ (gγ - delta) (g - delta) 0 x1 x2).cycleDifference = 0 := by
  unfold cycleDifference lambda01 lambda02 lambda12
  ring

/-- The B(4) rate table (A.11) satisfies (A.2). -/
theorem cycleDifference_eq_zero_of_A11 (x1 x2 g gα delta : K) :
    (Triangle.mk (gα - delta) gα g 0 0 (g - delta) 0 x1 x2).cycleDifference = 0 := by
  unfold cycleDifference lambda01 lambda02 lambda12
  ring

/-- The repeated quadratic monomial as printed in (A.5) gives a false
identity even on a scalar representation with nonzero forward rates.
This tests the identity before the extra specialization (A.2). -/
theorem counterexample_printed_A5 :
    ∃ (t : Triangle ℚ) (d0 d1 d2 : ℚ), t.ForwardNonzero ∧ t.Diamond ∧
      (t.g01 * (d0 * d1) - t.g10 * (d1 * d0) = t.x1 * d0 - t.x0 * d1) ∧
      (t.g02 * (d0 * d2) - t.g20 * (d2 * d0) = t.x2 * d0 - t.x0 * d2) ∧
      (t.g12 * (d1 * d2) - t.g21 * (d2 * d1) = t.x2 * d1 - t.x1 * d2) ∧
      t.cycleDifference * (t.x0 * t.g21 * (d2 * d1) + t.x1 * t.g20 * (d2 * d0) +
        t.x2 * t.g21 * (d2 * d1) + t.x1 * t.x2 * d0 - t.x0 * t.x1 * d2) +
        t.x0 * t.g12 * t.g21 * (d1 * d2 - d2 * d1) +
        t.x1 * t.g02 * t.g20 * (d2 * d0 - d0 * d2) +
        t.x2 * t.g01 * t.g10 * (d0 * d1 - d1 * d0) ≠ 0 := by
  refine ⟨⟨1, 1, 2, 0, 0, 1, 0, 0, 1⟩, 0, 1, 1, ?_⟩
  norm_num [ForwardNonzero, Diamond, cycleDifference, lambda01, lambda02, lambda12]

end Triangle

section Trace

variable {I K : Type*} [LinearOrder I] [Field K]

/-- A nonvanishing scalar potential gives a character of the full
presented algebra and hence a cyclic linear functional. -/
def scalarCharacter (p : Parameters I K) (f : I → K) (hf : ∀ i, f i ≠ 0)
    (hpot : ∀ i j, rateDifference p.g i j = f j - f i) : p.Presented →ₐ[K] K :=
  p.lift (fun i => p.x i / f i) (by
    intro i j _
    simpa only [Parameters.relationLeft, Parameters.relationRight, smul_eq_mul] using
      scalar_diffusion_relation p.g p.x f hf hpot i j)

@[simp]
theorem scalarCharacter_generator (p : Parameters I K) (f : I → K) (hf : ∀ i, f i ≠ 0)
    (hpot : ∀ i j, rateDifference p.g i j = f j - f i) (i : I) :
    scalarCharacter p f hf hpot (p.generator i) = p.x i / f i :=
  p.lift_generator _ _ i

/-- Appendix A's cycle condition supplies a trace with value 1 on the unit.
The letter values are those of (A.3)–(A.4). -/
theorem appendixA_exists_cyclic_trace [Infinite K] (p : Parameters (Fin 3) K)
    (hcycle : p.g 0 1 - p.g 1 0 + p.g 1 2 - p.g 2 1 + p.g 2 0 - p.g 0 2 = 0) :
    ∃ (f₀ : K) (trace : p.Presented →ₗ[K] K),
      (∀ i, appendixAPotential p.g f₀ i ≠ 0) ∧ trace 1 = 1 ∧
      (∀ a b, trace (a * b) = trace (b * a)) ∧
      ∀ i, trace (p.generator i) = p.x i / appendixAPotential p.g f₀ i := by
  obtain ⟨f₀, hf⟩ := exists_appendixAPotential_nonzero p.g
  let character := scalarCharacter p (appendixAPotential p.g f₀) hf
    (appendixAPotential_spec p.g f₀ hcycle)
  refine ⟨f₀, character.toLinearMap, hf, map_one character, ?_, fun i => ?_⟩
  · intro a b
    change character (a * b) = character (b * a)
    rw [map_mul, map_mul, mul_comm]
  · exact scalarCharacter_generator p (appendixAPotential p.g f₀) hf
      (appendixAPotential_spec p.g f₀ hcycle) i

end Trace

section Normalize

open scoped BigOperators

variable {I K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Partition function on the finite set of configurations under consideration. -/
def matrixProductPartition (states : Finset (List I)) (D : I → A) (weight : A →ₗ[K] K) : K :=
  ∑ word ∈ states, weight (wordProduct D word)

/-- Divide the common linear functional by the partition function. -/
def normalizedMatrixProduct (states : Finset (List I)) (D : I → A) (weight : A →ₗ[K] K) :
    A →ₗ[K] K :=
  (matrixProductPartition states D weight)⁻¹ • weight

theorem normalizedMatrixProduct_apply (states : Finset (List I)) (D : I → A)
    (weight : A →ₗ[K] K) (a : A) :
    normalizedMatrixProduct states D weight a =
      weight a / matrixProductPartition states D weight := by
  simp only [normalizedMatrixProduct, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A nonzero partition function makes the normalized weights sum to 1. -/
theorem normalizedMatrixProduct_total (states : Finset (List I)) (D : I → A)
    (weight : A →ₗ[K] K) (hz : matrixProductPartition states D weight ≠ 0) :
    matrixProductPartition states D (normalizedMatrixProduct states D weight) = 1 := by
  simp only [matrixProductPartition, normalizedMatrixProduct_apply, ← Finset.sum_div]
  exact div_self hz

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A nonnegative matrix-product weight with positive partition function
defines a normalized probability mass on the specified finite set. -/
theorem normalizedMatrixProduct_probability (states : Finset (List I)) (D : I → A)
    (weight : A →ₗ[K] K) (hz : 0 < matrixProductPartition states D weight)
    (hnonneg : ∀ w ∈ states, 0 ≤ weight (wordProduct D w)) :
    (∀ w ∈ states, 0 ≤ normalizedMatrixProduct states D weight (wordProduct D w)) ∧
      matrixProductPartition states D (normalizedMatrixProduct states D weight) = 1 := by
  refine ⟨?_, normalizedMatrixProduct_total states D weight hz.ne'⟩
  intro w hw
  rw [normalizedMatrixProduct_apply]
  exact div_nonneg (hnonneg w hw) hz.le

/-- The trace weights (1.3), normalized to unit mass, are nonnegative and
satisfy every periodic stationary equation, conditional on nonnegative
unnormalized weights and positive total mass. -/
theorem matrixProduct_periodic_probability
    (states : Finset (List I)) (g : I → I → K) (x : I → K) (D : I → A)
    (trace : A →ₗ[K] K) (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (hrel : MatrixProductRelations g x D) (hz : 0 < matrixProductPartition states D trace)
    (hnonneg : ∀ w ∈ states, 0 ≤ trace (wordProduct D w)) :
    let probability := normalizedMatrixProduct states D trace
    ((∀ w ∈ states, 0 ≤ probability (wordProduct D w)) ∧
      matrixProductPartition states D probability = 1) ∧
    ∀ a b middle, bulkBalance g D probability 1 (a :: middle ++ [b]) +
      (g b a * probability (wordProduct D (a :: middle ++ [b])) -
        g a b * probability (wordProduct D (b :: middle ++ [a]))) = 0 := by
  refine ⟨normalizedMatrixProduct_probability states D trace hz hnonneg, ?_⟩
  apply matrixProduct_periodic_balance g x D _ _ hrel
  intro u v
  rw [normalizedMatrixProduct_apply, normalizedMatrixProduct_apply, hcyc]

/-- The open-chain weights (1.7), normalized to unit mass, are nonnegative
and satisfy every stationary equation with the boundary data (1.12). -/
theorem matrixProduct_open_probability [Fintype I]
    (states : Finset (List I)) (g left right : I → I → K) (x : I → K) (D : I → A)
    (weight : A →ₗ[K] K) (hrel : MatrixProductRelations g x D)
    (hleft : ∀ a v, weight (((∑ z, left z a • D z) + x a • (1 : A)) * v) = 0)
    (hright : ∀ a v, weight (v * ((∑ z, right z a • D z) - x a • (1 : A))) = 0)
    (hz : 0 < matrixProductPartition states D weight)
    (hnonneg : ∀ w ∈ states, 0 ≤ weight (wordProduct D w)) :
    let probability := normalizedMatrixProduct states D weight
    ((∀ w ∈ states, 0 ≤ probability (wordProduct D w)) ∧
      matrixProductPartition states D probability = 1) ∧
    ∀ a b middle, bulkBalance g D probability 1 (a :: middle ++ [b]) -
      (∑ z, left z a * probability (wordProduct D (z :: middle ++ [b]))) -
      (∑ z, right z b * probability (wordProduct D (a :: middle ++ [z]))) = 0 := by
  refine ⟨normalizedMatrixProduct_probability states D weight hz hnonneg, ?_⟩
  apply matrixProduct_open_balance g left right x D _ hrel
  · intro a v
    rw [normalizedMatrixProduct_apply, hleft, zero_div]
  · intro a v
    rw [normalizedMatrixProduct_apply, hright, zero_div]

/-- Distinct words having the same particle multiplicities as the prototype. -/
def permutationSector [DecidableEq I] (prototype : List I) : Finset (List I) :=
  prototype.permutations.toFinset

@[simp]
theorem mem_permutationSector [DecidableEq I] {prototype w : List I} :
    w ∈ permutationSector prototype ↔ w.Perm prototype := by
  rw [permutationSector, List.mem_toFinset, List.mem_permutations]

omit [IsStrictOrderedRing K] in
/-- Scalar weights with positive common value give the uniform probability
on each fixed-multiplicity sector of the ring. -/
theorem scalar_matrixProduct_uniform [DecidableEq I] (prototype : List I) (D : I → K)
    (hp : 0 < wordProduct D prototype) {w : List I} (hw : w.Perm prototype) :
    normalizedMatrixProduct (permutationSector prototype) D (LinearMap.id : K →ₗ[K] K)
      (wordProduct D w) = 1 / ((permutationSector prototype).card : K) := by
  let S := permutationSector prototype
  have hpart : matrixProductPartition S D (LinearMap.id : K →ₗ[K] K) =
      (S.card : K) * wordProduct D prototype := by
    rw [matrixProductPartition]
    calc
      _ = ∑ _word ∈ S, wordProduct D prototype := by
        apply Finset.sum_congr rfl
        intro u hu
        exact scalar_wordWeight_perm D (mem_permutationSector.mp hu)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [normalizedMatrixProduct_apply, hpart]
  change wordProduct D w / ((S.card : K) * wordProduct D prototype) = 1 / (S.card : K)
  rw [show wordProduct D w = wordProduct D prototype from scalar_wordWeight_perm D hw]
  rw [mul_comm (S.card : K), ← div_div, div_self hp.ne']

end Normalize

end DiffusionAlgebras
