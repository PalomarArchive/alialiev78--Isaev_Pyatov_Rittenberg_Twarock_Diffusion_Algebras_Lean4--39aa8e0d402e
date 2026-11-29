module

public import DiffusionAlgebras.Presentation
public import DiffusionAlgebras.Normalization
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.Basic

/-! Coefficient vectors of finite word expansions. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

abbrev OrderedCoefficients (n : Nat) (K : Type*) [Zero K] :=
  {w : Word n // Descending w} →₀ K

noncomputable def orderedCoefficient (w : Word n) : OrderedCoefficients n K := by
  classical
  exact if hw : Descending w then Finsupp.single ⟨w, hw⟩ 1 else 0

/-- Collect the coefficients of decreasing words in one finite expansion. -/
noncomputable def expansionCoefficients (p : Parameters (Fin n) K) {w : Word n}
    (e : WordExpansion w) : OrderedCoefficients n K :=
  e.evaluate orderedCoefficient fun a b swapped first second =>
    (p.g b a / p.g a b) • swapped + (p.x b / p.g a b) • first -
      (p.x a / p.g a b) • second

/-- Independence of the expansion tree used to collect coefficients. -/
def ExpansionCoherent (p : Parameters (Fin n) K) : Prop :=
  ∀ w : Word n, ∀ e f : WordExpansion w,
    p.expansionCoefficients e = p.expansionCoefficients f

/-- Choose an expansion and collect its coefficients. Coherence makes the
choice irrelevant. -/
noncomputable def normalForm (p : Parameters (Fin n) K) (w : Word n) :
    OrderedCoefficients n K :=
  p.expansionCoefficients (Classical.choice (exists_word_expansion w))

theorem normalForm_of_descending (p : Parameters (Fin n) K) (h : p.ExpansionCoherent)
    (w : {w : Word n // Descending w}) :
    p.normalForm w.val = Finsupp.single w 1 := by
  classical
  unfold normalForm
  rw [h _ _ (.ordered w.val w.property)]
  simp [expansionCoefficients, WordExpansion.evaluate, orderedCoefficient, w.property]

theorem normalForm_rewrite (p : Parameters (Fin n) K) (h : p.ExpansionCoherent)
    (u v : Word n) (a b : Fin n) (hab : a < b) :
    p.normalForm (u ++ a :: b :: v) =
      (p.g b a / p.g a b) • p.normalForm (u ++ b :: a :: v) +
      (p.x b / p.g a b) • p.normalForm (u ++ a :: v) -
      (p.x a / p.g a b) • p.normalForm (u ++ b :: v) := by
  let first := Classical.choice (exists_word_expansion (u ++ a :: v))
  let second := Classical.choice (exists_word_expansion (u ++ b :: v))
  let swapped := Classical.choice (exists_word_expansion (u ++ b :: a :: v))
  unfold normalForm
  rw [h _ _ (.fork u v a b hab swapped first second)]
  rfl

/-- Evaluation in the presented algebra agrees with every coefficient expansion. -/
theorem word_of_expansionCoefficients (p : Parameters (Fin n) K) (hg : p.ForwardNonzero)
    {w : Word n} (e : WordExpansion w) :
    Finsupp.linearCombination K p.orderedWord (p.expansionCoefficients e) = p.word w := by
  classical
  induction e with
  | ordered w hw =>
      simp [expansionCoefficients, WordExpansion.evaluate, orderedCoefficient, hw, orderedWord]
  | fork u v a b hab swapped first second hSwap hFirst hSecond =>
      change Finsupp.linearCombination K p.orderedWord
        ((p.g b a / p.g a b) • p.expansionCoefficients swapped +
          (p.x b / p.g a b) • p.expansionCoefficients first -
          (p.x a / p.g a b) • p.expansionCoefficients second) = _
      rw [map_sub, map_add, map_smul, map_smul, map_smul, hSwap, hFirst, hSecond]
      exact (p.word_rewrite u v hab (hg a b hab)).symm

theorem expansionCoherent_of_linearIndependent (p : Parameters (Fin n) K)
    (hg : p.ForwardNonzero) (hi : LinearIndependent K p.orderedWord) :
    p.ExpansionCoherent := by
  intro w e f
  apply hi.finsuppLinearCombination_injective
  rw [p.word_of_expansionCoefficients hg e, p.word_of_expansionCoefficients hg f]

/-- The ordered words form a PBW basis precisely when their coefficient
expansions are independent of the reduction tree. -/
theorem expansionCoherent_iff_linearIndependent (p : Parameters (Fin n) K)
    (hg : p.ForwardNonzero) : p.ExpansionCoherent ↔ LinearIndependent K p.orderedWord := by
  refine ⟨?_, p.expansionCoherent_of_linearIndependent hg⟩
  intro h
  exact p.orderedWords_linearIndependent_of_normalizer hg p.normalForm
    (p.normalForm_rewrite h) (p.normalForm_of_descending h)

end DiffusionAlgebras.Parameters
