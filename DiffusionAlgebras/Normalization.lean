module

public import DiffusionAlgebras.Presentation
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Tactic.Module

/-!
# From a coherent normalizer to a PBW basis

A word evaluation respecting the three-term rule in arbitrary word contexts
extends linearly to the free algebra and factors through its diffusion
presentation. If the evaluation takes each descending word to the corresponding
coordinate vector, the descending words are linearly independent in the quotient.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {F : Type*} [Field F]
variable {M : Type*} [AddCommGroup M] [Module F M]

/-- A word evaluation respects all applications of the oriented diffusion rule,
including applications in arbitrary left and right word contexts. -/
def RespectsRewrites (p : Parameters (Fin n) F) (value : Word n → M) : Prop :=
  ∀ (u v : Word n) (i j : Fin n), i < j →
    value (u ++ i :: j :: v) =
      (p.g j i / p.g i j) • value (u ++ j :: i :: v) +
        (p.x j / p.g i j) • value (u ++ i :: v) -
          (p.x i / p.g i j) • value (u ++ j :: v)

private noncomputable abbrev freeEquiv (F : Type*) [Field F] (n : Nat) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := F) (X := Fin n)

private def freeWord (F : Type*) [Field F] (w : Word n) : FreeAlgebra F (Fin n) :=
  FreeMonoid.lift (FreeAlgebra.ι F) (FreeMonoid.ofList w)

private theorem freeWord_append (u v : Word n) :
    freeWord F (u ++ v) = freeWord F u * freeWord F v := by
  simp only [freeWord, FreeMonoid.ofList_append, map_mul]

private theorem freeWord_singleton (i : Fin n) : freeWord F [i] = FreeAlgebra.ι F i := by
  simp [freeWord]

private theorem freeEquiv_symm_of (m : FreeMonoid (Fin n)) :
    (freeEquiv F n).symm (MonoidAlgebra.of F _ m) = freeWord F (FreeMonoid.toList m) := by
  rw [freeWord, FreeMonoid.ofList_toList]
  exact MonoidAlgebra.lift_of (FreeMonoid.lift (FreeAlgebra.ι F)) m

private theorem freeEquiv_word (w : Word n) :
    freeEquiv F n (freeWord F w) = MonoidAlgebra.of F _ (FreeMonoid.ofList w) := by
  apply (freeEquiv F n).symm.injective
  rw [AlgEquiv.symm_apply_apply, freeEquiv_symm_of, FreeMonoid.toList_ofList]

/-- Extend a word evaluation linearly to the free algebra. -/
private noncomputable def evalFree (value : Word n → M) :
    FreeAlgebra F (Fin n) →ₗ[F] M :=
  Finsupp.linearCombination F (value ∘ FreeMonoid.toList) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv F).toLinearMap ∘ₗ (freeEquiv F n).toLinearEquiv.toLinearMap

private theorem evalFree_word (value : Word n → M) (w : Word n) :
    evalFree (F := F) value (freeWord F w) = value w := by
  change Finsupp.linearCombination F (value ∘ FreeMonoid.toList)
    (freeEquiv F n (freeWord F w)).coeff = value w
  rw [freeEquiv_word]
  change Finsupp.linearCombination F (value ∘ FreeMonoid.toList)
    (Finsupp.single (FreeMonoid.ofList w) 1) = value w
  simp

private theorem quotientHom_freeWord (p : Parameters (Fin n) F) (w : Word n) :
    p.quotientHom (freeWord F w) = p.word w := by
  induction w with
  | nil =>
    simp [freeWord]
  | cons i w ih =>
    rw [show i :: w = [i] ++ w from rfl, freeWord_append, map_mul,
      freeWord_singleton, ih]
    rfl

/-- Two polynomials are related if the evaluation agrees in all polynomial contexts. -/
private def contextCongruence (N : FreeAlgebra F (Fin n) →ₗ[F] M) :
    RingCon (FreeAlgebra F (Fin n)) where
  r a b := ∀ u v, N ((u * a) * v) = N ((u * b) * v)
  iseqv :=
    ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
  add' := by
    intro a b c d hab hcd u v
    simp only [mul_add, add_mul, map_add, hab u v, hcd u v]
  mul' := by
    intro a b c d hab hcd u v
    have right : N (u * b * (c * v)) = N (u * b * (d * v)) := by
      simpa only [mul_assoc] using hcd (u * b) v
    simpa only [mul_assoc] using (hab u (c * v)).trans right

private theorem evalFree_rel_word_context (p : Parameters (Fin n) F) (hg : p.ForwardNonzero)
    (value : Word n → M) (hv : p.RespectsRewrites value)
    (u v : Word n) (i j : Fin n) (hij : i < j) :
    evalFree (F := F) value (freeWord F u * p.relationLeft (FreeAlgebra.ι F) i j * freeWord F v) =
      evalFree (F := F) value (freeWord F u * p.relationRight (FreeAlgebra.ι F) i j * freeWord F v) := by
  have h := congrArg (fun z : M => p.g i j • z) (hv u v i j hij)
  simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ (hg i j hij)] at h
  simp only [relationLeft, relationRight, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    map_sub, map_smul, ← freeWord_singleton, ← freeWord_append, evalFree_word,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [h]
  module

private theorem evalFree_rel_context (p : Parameters (Fin n) F) (hg : p.ForwardNonzero)
    (value : Word n → M) (hv : p.RespectsRewrites value)
    (i j : Fin n) (hij : i < j) :
    contextCongruence (evalFree (F := F) value)
      (p.relationLeft (FreeAlgebra.ι F) i j) (p.relationRight (FreeAlgebra.ι F) i j) := by
  intro u v
  obtain ⟨u, rfl⟩ := (freeEquiv F n).symm.surjective u
  obtain ⟨v, rfl⟩ := (freeEquiv F n).symm.surjective v
  induction u using MonoidAlgebra.induction_on generalizing v with
  | of u =>
    induction v using MonoidAlgebra.induction_on with
    | of v =>
      rw [freeEquiv_symm_of, freeEquiv_symm_of]
      exact evalFree_rel_word_context p hg value hv (FreeMonoid.toList u) (FreeMonoid.toList v)
        i j hij
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | smul r a ha => simp only [map_smul, mul_smul_comm, ha]
  | add a b ha hb => simp only [map_add, add_mul, ha v, hb v]
  | smul r a ha => simp only [map_smul, smul_mul_assoc, ha v]

private theorem congruence_le_contextCongruence (p : Parameters (Fin n) F)
    (hg : p.ForwardNonzero) (value : Word n → M) (hv : p.RespectsRewrites value) :
    p.congruence ≤ contextCongruence (evalFree (F := F) value) := by
  rw [congruence, RingCon.ringConGen_le]
  intro a b h
  obtain ⟨i, j, hij⟩ := h
  exact evalFree_rel_context p hg value hv i j hij

/-- Any context-compatible word evaluation induces a linear map on the
actual quotient by the diffusion relations. -/
@[no_expose] noncomputable def liftEvaluation (p : Parameters (Fin n) F) (hg : p.ForwardNonzero)
    (value : Word n → M) (hv : p.RespectsRewrites value) : p.Presented →ₗ[F] M where
  toFun := Quotient.lift (evalFree (F := F) value) fun a b h => by
    have heq := congruence_le_contextCongruence p hg value hv h 1 1
    simpa only [one_mul, mul_one] using heq
  map_add' := by
    intro a b
    obtain ⟨u, rfl⟩ := p.quotientHom_surjective a
    obtain ⟨v, rfl⟩ := p.quotientHom_surjective b
    rw [← map_add p.quotientHom]
    exact map_add (evalFree (F := F) value) u v
  map_smul' := by
    intro c a
    obtain ⟨u, rfl⟩ := p.quotientHom_surjective a
    rw [← map_smul p.quotientHom]
    exact map_smul (evalFree (F := F) value) c u

@[simp] theorem liftEvaluation_word (p : Parameters (Fin n) F) (hg : p.ForwardNonzero)
    (value : Word n → M) (hv : p.RespectsRewrites value) (w : Word n) :
    p.liftEvaluation hg value hv (p.word w) = value w := by
  rw [← quotientHom_freeWord]
  exact evalFree_word (F := F) value w

/-- A compatible evaluation into ordered-word coordinates and with the specified
values on descending words proves linear independence in the quotient. -/
theorem orderedWords_linearIndependent_of_normalizer (p : Parameters (Fin n) F)
    (hg : p.ForwardNonzero)
    (value : Word n → ({w : Word n // Descending w} →₀ F))
    (hv : p.RespectsRewrites value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.1 = Finsupp.single w 1) :
    LinearIndependent F p.orderedWord := by
  apply LinearIndependent.of_comp (p.liftEvaluation hg value hv)
  have heq : (p.liftEvaluation hg value hv : p.Presented → _) ∘ p.orderedWord =
      fun w => Finsupp.single w 1 := by
    funext w
    change p.liftEvaluation hg value hv (p.word w.1) = Finsupp.single w 1
    rw [liftEvaluation_word, hordered]
  rw [heq]
  exact Finsupp.linearIndependent_single_one F {w : Word n // Descending w}

/-- The basis (2.2) obtained from a compatible normalizer. -/
noncomputable def orderedBasisOfNormalizer (p : Parameters (Fin n) F)
    (hg : p.ForwardNonzero)
    (value : Word n → ({w : Word n // Descending w} →₀ F))
    (hv : p.RespectsRewrites value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.1 = Finsupp.single w 1) :
    Module.Basis {w : Word n // Descending w} F p.Presented :=
  Module.Basis.mk (p.orderedWords_linearIndependent_of_normalizer hg value hv hordered)
    (p.orderedWords_span_top hg).ge

@[simp] theorem orderedBasisOfNormalizer_apply (p : Parameters (Fin n) F)
    (hg : p.ForwardNonzero)
    (value : Word n → ({w : Word n // Descending w} →₀ F))
    (hv : p.RespectsRewrites value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.1 = Finsupp.single w 1)
    (w : {w : Word n // Descending w}) :
    p.orderedBasisOfNormalizer hg value hv hordered w = p.orderedWord w :=
  Module.Basis.mk_apply _ _ _

/-- With nonzero forward rates, the remaining basis condition is exactly the
existence of a context-compatible evaluation into ordered-word coordinates. -/
theorem orderedWords_linearIndependent_iff_exists_normalizer (p : Parameters (Fin n) F)
    (hg : p.ForwardNonzero) :
    LinearIndependent F p.orderedWord ↔
      ∃ value : Word n → ({w : Word n // Descending w} →₀ F),
        p.RespectsRewrites value ∧
          ∀ w : {w : Word n // Descending w}, value w.1 = Finsupp.single w 1 := by
  constructor
  · intro hind
    let b := Module.Basis.mk hind (p.orderedWords_span_top hg).ge
    refine ⟨fun w => b.repr (p.word w), ?_, ?_⟩
    · intro u v i j hij
      simp only [p.word_rewrite u v hij (hg i j hij), map_add, map_sub, map_smul]
    · intro w
      change b.repr (p.orderedWord w) = _
      have hw : b w = p.orderedWord w := Module.Basis.mk_apply _ _ _
      rw [← hw, Module.Basis.repr_self]
  · rintro ⟨value, hvalue, hordered⟩
    exact p.orderedWords_linearIndependent_of_normalizer hg value hvalue hordered

end DiffusionAlgebras.Parameters
