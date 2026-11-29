module

public import DiffusionAlgebras.ContextEvaluation
public import DiffusionAlgebras.NormalForm

/-! Induction on the weight of a word reduces expansion coherence to
agreement of its first rewrites. -/

public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

private theorem expansion_starts_at (p : Parameters (Fin n) K)
    {w : Word n} (e : WordExpansion w)
    (ih : ∀ w', wordReductionWeight w' < wordReductionWeight w →
      ∀ e f : WordExpansion w', p.expansionCoefficients e = p.expansionCoefficients f) :
    (Descending w ∧ p.expansionCoefficients e = orderedCoefficient w) ∨
      (∃ (u v : Word n) (a b : Fin n), a < b ∧ w = u ++ a :: b :: v ∧
        p.expansionCoefficients e = p.contextualValue p.normalForm u v a b) := by
  cases e with
  | ordered w hw => exact Or.inl ⟨hw, rfl⟩
  | fork u v a b hab es ea eb =>
      have hS := ih _ (SupportStep.swap u v hab).weight_lt es
        (Classical.choice (exists_word_expansion (u ++ b :: a :: v)))
      have hA := ih _ (SupportStep.keepFirst u v hab).weight_lt ea
        (Classical.choice (exists_word_expansion (u ++ a :: v)))
      have hB := ih _ (SupportStep.keepSecond u v hab).weight_lt eb
        (Classical.choice (exists_word_expansion (u ++ b :: v)))
      refine Or.inr ⟨u, v, a, b, hab, rfl, ?_⟩
      rw [p.contextualValue_eq]
      change (p.g b a / p.g a b) • p.expansionCoefficients es +
          (p.x b / p.g a b) • p.expansionCoefficients ea -
          (p.x a / p.g a b) • p.expansionCoefficients eb = _
      rw [hS, hA, hB]
      rfl

private theorem normalForm_contextual_of_coherentAt (p : Parameters (Fin n) K)
    (u v : Word n) (a b : Fin n) (hab : a < b)
    (h : ∀ e f : WordExpansion (u ++ a :: b :: v),
      p.expansionCoefficients e = p.expansionCoefficients f) :
    p.normalForm (u ++ a :: b :: v) = p.contextualValue p.normalForm u v a b := by
  have chosen := h (Classical.choice (exists_word_expansion (u ++ a :: b :: v)))
    (.fork u v a b hab
      (Classical.choice (exists_word_expansion (u ++ b :: a :: v)))
      (Classical.choice (exists_word_expansion (u ++ a :: v)))
      (Classical.choice (exists_word_expansion (u ++ b :: v))))
  rw [p.contextualValue_eq]
  exact chosen

/-- Agreement of the first rewrites, assuming the chosen evaluation already
respects all smaller rewrites, suffices for agreement of every finite
expansion tree. -/
theorem expansionCoherent_of_first_rewrites_agree (p : Parameters (Fin n) K)
    (agree : ∀ w : Word n, p.RewritesBelow p.normalForm w →
      ∀ (u v u' v' : Word n) (a b a' b' : Fin n), a < b → a' < b' →
        w = u ++ a :: b :: v → w = u' ++ a' :: b' :: v' →
        p.contextualValue p.normalForm u v a b = p.contextualValue p.normalForm u' v' a' b') :
    p.ExpansionCoherent := by
  intro w
  induction w using (measure (wordReductionWeight (n := n))).wf.induction with
  | h w ih =>
      intro e f
      rcases p.expansion_starts_at e ih with ⟨he, eqe⟩ | ⟨u, v, a, b, hab, hwe, eqe⟩
      · rcases p.expansion_starts_at f ih with ⟨_, eqf⟩ | ⟨u, v, a, b, hab, hwf, _⟩
        · exact eqe.trans eqf.symm
        · subst w
          exact ((descending_iff_irreducible _).mp he _ (.swap u v hab)).elim
      · rcases p.expansion_starts_at f ih with ⟨hf, _⟩ | ⟨u', v', a', b', hab', hwf, eqf⟩
        · subst w
          exact ((descending_iff_irreducible _).mp hf _ (.swap u v hab)).elim
        · have below : p.RewritesBelow p.normalForm w := by
            intro left right i j hij hlt
            exact p.normalForm_contextual_of_coherentAt left right i j hij (ih _ hlt)
          exact eqe.trans ((agree w below u v u' v' a b a' b' hab hab' hwe hwf).trans eqf.symm)

end DiffusionAlgebras.Parameters
