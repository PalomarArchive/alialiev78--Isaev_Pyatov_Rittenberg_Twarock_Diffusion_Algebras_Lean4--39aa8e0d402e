module

public import DiffusionAlgebras.CubicContext
public import DiffusionAlgebras.DisjointContext
public import DiffusionAlgebras.ExpansionInduction
public import DiffusionAlgebras.RedexPositions

/-! The PBW criterion for diffusion relations, with the required instance of
Bergman's Diamond Lemma proved by well-founded induction on words. -/

public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

private theorem first_rewrites_agree (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    (w : Word n) (below : p.RewritesBelow p.normalForm w)
    (u v u' v' : Word n) (a b a' b' : Fin n) (hab : a < b) (hab' : a' < b')
    (hw : w = u ++ a :: b :: v) (hw' : w = u' ++ a' :: b' :: v') :
    p.contextualValue p.normalForm u v a b =
      p.contextualValue p.normalForm u' v' a' b' := by
  subst w
  cases compare_redex_positions hw' with
  | same u a b v => rfl
  | overlapLeft u a b c v =>
      exact p.contextualValue_overlap hf hd p.normalForm _ _ _ _ _ hab hab' below
  | overlapRight u a b c v =>
      symm
      apply p.contextualValue_overlap hf hd p.normalForm _ _ _ _ _ hab' hab
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using below
  | disjointLeft u a b m c d v =>
      apply p.contextualValue_disjoint p.normalForm _ _ _ _ _ _ _ hab hab'
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using below
  | disjointRight u a b m c d v =>
      symm
      apply p.contextualValue_disjoint p.normalForm _ _ _ _ _ _ _ hab' hab
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using below

/-- The six scalar diamond equations make all finite expansion trees agree,
including for inhomogeneous parameters. -/
theorem expansionCoherent_of_diamond (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) : p.ExpansionCoherent :=
  p.expansionCoherent_of_first_rewrites_agree (p.first_rewrites_agree hf hd)

/-- With nonzero forward rates, the six scalar conditions (2.5)–(2.10)
are equivalent to linear independence of the decreasing words in the
algebra presented by (1.11). Those words always span under (2.3). -/
theorem orderedWords_linearIndependent_iff_diamond (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) : LinearIndependent K p.orderedWord ↔ p.Diamond :=
  ⟨p.diamond_of_orderedWords_linearIndependent hf,
    fun hd => (p.expansionCoherent_iff_linearIndependent hf).mp
      (p.expansionCoherent_of_diamond hf hd)⟩

/-- The PBW basis of the presented algebra under the diamond conditions. -/
noncomputable def pbwBasis (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) :
    Module.Basis {w : Word n // Descending w} K p.Presented :=
  Module.Basis.mk ((p.orderedWords_linearIndependent_iff_diamond hf).mpr hd)
    (p.orderedWords_span_top hf).ge

@[simp]
theorem pbwBasis_apply (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (w : {w : Word n // Descending w}) :
    p.pbwBasis hf hd w = p.orderedWord w :=
  Module.Basis.mk_apply _ _ _

end DiffusionAlgebras.Parameters
