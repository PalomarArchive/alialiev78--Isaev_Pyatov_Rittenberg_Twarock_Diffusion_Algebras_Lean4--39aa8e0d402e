module

public import DiffusionAlgebras.Presentation
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

/-!
# PBW basis for homogeneous diffusion relations

For type D, every `x_i` vanishes. On the vector space with basis indexed by
exponent vectors, generator `i` raises the `i`-th exponent. It weights the
basis vector by the product of ratios for the `j > i` letters it crosses.
These operators satisfy the homogeneous relations, even when a reverse rate
vanishes. Applied to the zero exponent vector, an ordered word produces its
corresponding basis vector with coefficient one.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

private abbrev Exponent (n : Nat) := Fin n → Nat
private abbrev ExponentSpace (n : Nat) (K : Type*) [Zero K] := Exponent n →₀ K

private def exponent (word : Word n) : Exponent n := fun i => word.count i

private def raise (i : Fin n) (powers : Exponent n) : Exponent n :=
  fun j => powers j + if i = j then 1 else 0

private theorem raise_comm (i j : Fin n) (powers : Exponent n) :
    raise i (raise j powers) = raise j (raise i powers) := by
  funext k
  simp only [raise]
  omega

private theorem exponent_cons (i : Fin n) (word : Word n) :
    exponent (i :: word) = raise i (exponent word) := by
  funext j
  simp [exponent, raise, List.count_cons]

private theorem exponent_injective :
    Function.Injective (fun w : {w : Word n // Descending w} => exponent w.1) := by
  intro u v eq
  apply Subtype.ext
  apply descending_eq_of_perm u.2 v.2
  apply List.perm_iff_count.mpr
  exact congrFun eq

private def scalarFactor (p : Parameters (Fin n) K) (i j : Fin n) : K :=
  if i < j then p.g j i / p.g i j else 1

private def raisingFactor (p : Parameters (Fin n) K) (i : Fin n) (powers : Exponent n) : K :=
  ∏ j, scalarFactor p i j ^ powers j

private theorem raisingFactor_raise (p : Parameters (Fin n) K) (i j : Fin n)
    (powers : Exponent n) :
    raisingFactor p i (raise j powers) = raisingFactor p i powers * scalarFactor p i j := by
  simp only [raisingFactor, raise, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

private theorem raisingFactor_ordered (p : Parameters (Fin n) K) {i : Fin n} {w : Word n}
    (ordered : Descending (i :: w)) : raisingFactor p i (exponent w) = 1 := by
  apply Finset.prod_eq_one
  intro j _
  by_cases hij : i < j
  · have notMem : j ∉ w := fun hw => (not_le_of_gt hij) ((List.pairwise_cons.mp ordered).1 j hw)
    simp [exponent, List.count_eq_zero_of_not_mem notMem]
  · simp [scalarFactor, hij]

private noncomputable def creator (p : Parameters (Fin n) K) (i : Fin n) :
    Module.End K (ExponentSpace n K) :=
  Finsupp.lift (ExponentSpace n K) K (Exponent n)
    (fun powers => Finsupp.single (raise i powers) (raisingFactor p i powers))

private theorem creator_single (p : Parameters (Fin n) K) (i : Fin n)
    (powers : Exponent n) (coefficient : K) :
    creator p i (Finsupp.single powers coefficient) =
      Finsupp.single (raise i powers) (coefficient * raisingFactor p i powers) := by
  simp [creator, Finsupp.smul_single, smul_eq_mul]

private theorem creator_relations (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    (homogeneous : ∀ i, p.x i = 0) : p.SatisfiesRelations (creator p) := by
  intro i j hij
  unfold relationLeft relationRight
  simp only [homogeneous, zero_smul, sub_self]
  apply sub_eq_zero.mpr
  apply Finsupp.lhom_ext
  intro powers coefficient
  simp only [LinearMap.smul_apply, Module.End.mul_apply, creator_single, Finsupp.smul_single,
    smul_eq_mul, raisingFactor_raise]
  rw [raise_comm i j]
  congr 1
  have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
  simp only [scalarFactor, ite_eq_left hij, ite_eq_right hji, mul_one]
  calc
    p.g i j * (coefficient * raisingFactor p j powers *
        (raisingFactor p i powers * (p.g j i / p.g i j))) =
      coefficient * raisingFactor p j powers * raisingFactor p i powers *
        (p.g i j * (p.g j i / p.g i j)) := by ring
    _ = p.g j i * (coefficient * raisingFactor p i powers * raisingFactor p j powers) := by
      rw [mul_div_cancel₀ _ (hg i j hij)]
      ring

private noncomputable def coefficientMap (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    (homogeneous : ∀ i, p.x i = 0) : p.Presented →ₗ[K] ExponentSpace n K :=
  let representation := p.lift (creator p) (creator_relations p hg homogeneous)
  { toFun := fun value => representation value (Finsupp.single 0 1)
    map_add' := by simp
    map_smul' := by simp }

private theorem coefficientMap_ordered (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    (homogeneous : ∀ i, p.x i = 0) {w : Word n} (ordered : Descending w) :
    coefficientMap p hg homogeneous (p.word w) = Finsupp.single (exponent w) 1 := by
  let representation := p.lift (creator p) (creator_relations p hg homogeneous)
  change representation (p.word w) (Finsupp.single 0 1) = Finsupp.single (exponent w) 1
  induction w with
  | nil =>
      rw [word_nil, map_one, Module.End.one_apply]
      rfl
  | cons i tail ih =>
      simp only [word_cons, map_mul, Module.End.mul_apply, representation, lift_generator]
      rw [ih (List.pairwise_cons.mp ordered).2, creator_single,
        raisingFactor_ordered p ordered, mul_one, exponent_cons]

/-- For type D, the decreasing monomials are linearly independent in the
actual quotient algebra of (1.11). The nonzero rates are precisely the
forward rates from (2.3). -/
theorem homogeneous_orderedWords_linearIndependent (p : Parameters (Fin n) K)
    (hg : p.ForwardNonzero) (homogeneous : ∀ i, p.x i = 0) :
    LinearIndependent K p.orderedWord := by
  apply LinearIndependent.of_comp (coefficientMap p hg homogeneous)
  have images : coefficientMap p hg homogeneous ∘ p.orderedWord =
      fun w => Finsupp.single (exponent w.1) 1 := by
    funext w
    exact coefficientMap_ordered p hg homogeneous w.2
  rw [images]
  exact (Finsupp.linearIndependent_single_one (R := K) (ι := Exponent n)).comp _
    exponent_injective

/-- The PBW basis of the homogeneous (type D) diffusion algebra. -/
noncomputable def homogeneousPBWBasis (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    (homogeneous : ∀ i, p.x i = 0) : Module.Basis {w : Word n // Descending w} K p.Presented :=
  Module.Basis.mk (p.homogeneous_orderedWords_linearIndependent hg homogeneous)
    (p.orderedWords_span_top hg).ge

@[simp] theorem homogeneousPBWBasis_apply (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    (homogeneous : ∀ i, p.x i = 0) (w : {w : Word n // Descending w}) :
    p.homogeneousPBWBasis hg homogeneous w = p.orderedWord w :=
  Module.Basis.mk_apply _ _ _

end DiffusionAlgebras.Parameters
