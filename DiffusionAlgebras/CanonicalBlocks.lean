module

public import DiffusionAlgebras.Blending

/-! The canonical blocks remain connected after restriction to their own
inactive generators together with the common active generators. -/

public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Ring K]

omit [LinearOrder I] in
/-- Any ambient inactive path with both endpoints in the canonical block
remains a path in the restriction to that block and the active alphabet. -/
theorem inactivePath_blockRestriction (p : Parameters I K)
    (C : Quotient (Relation.EqvGen.setoid p.InactiveEdge)) {a b : I}
    (h : Relation.ReflTransGen p.InactiveEdge a b)
    (ha : p.blockAlphabet p.inactiveComponent C a)
    (hb : p.blockAlphabet p.inactiveComponent C b) :
    Relation.ReflTransGen (p.blockRestriction p.inactiveComponent C).InactiveEdge
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact .refl
  | @tail d e _ hedge ih =>
    have heC : p.inactiveComponent e = C := hb.resolve_left (fun he => he hedge.2.1)
    have hdC : p.inactiveComponent d = C :=
      (p.inactiveComponent_eq_iff.mpr (.single hedge)).trans heC
    have hd : p.blockAlphabet p.inactiveComponent C d := Or.inr hdC
    refine .tail (ih hd) ?_
    exact ⟨hedge.1, hedge.2.1, fun h => hedge.2.2.1 (congrArg Subtype.val h),
      hedge.2.2.2.1, hedge.2.2.2.2⟩

omit [LinearOrder I] in
/-- Every pair of inactive indices in one canonical restriction belongs to
the same connected component of its restricted inactive graph. -/
theorem canonicalBlock_inactiveComponent_eq (p : Parameters I K)
    (C : Quotient (Relation.EqvGen.setoid p.InactiveEdge))
    (a b : {i // p.blockAlphabet p.inactiveComponent C i})
    (ha : (p.blockRestriction p.inactiveComponent C).x a = 0)
    (hb : (p.blockRestriction p.inactiveComponent C).x b = 0) :
    (p.blockRestriction p.inactiveComponent C).inactiveComponent a =
      (p.blockRestriction p.inactiveComponent C).inactiveComponent b := by
  apply ((p.blockRestriction p.inactiveComponent C).inactiveComponent_eq_iff).mpr
  apply p.inactivePath_blockRestriction C _ a.property b.property
  exact p.inactiveComponent_eq_iff.mp
    ((a.property.resolve_left (fun h => h ha)).trans
      (b.property.resolve_left (fun h => h hb)).symm)

end DiffusionAlgebras.Parameters
