module

public import DiffusionAlgebras.NormalForm
public import DiffusionAlgebras.SquareDisjointContext
public import DiffusionAlgebras.RedexPositions
import Mathlib.Algebra.Module.Basic

/-! Well-founded normalization for any finite linear replacement of
ascending adjacent pairs, with a context-compatible decreasing weight. -/

@[expose] public section

namespace DiffusionAlgebras.WeightedSupport

variable {n : Nat} {K : Type*} [Field K]

/-- Each replacement word is strictly smaller in its surrounding context. -/
def WeightsDecrease (rules : Rules n K) (weight : Word n → Nat) : Prop :=
  ∀ (u v : Word n) (a b : Fin n), a < b → ∀ t ∈ rules a b,
    weight (u ++ t.1 ++ v) < weight (u ++ a :: b :: v)

/-- All contextual rewrite equations for words of smaller weight. -/
def RewritesBelow {V : Type*} [AddCommMonoid V] [Module K V]
    (rules : Rules n K) (weight : Word n → Nat) (value : Word n → V) (w : Word n) : Prop :=
  ∀ (u v : Word n) (a b : Fin n), a < b →
    weight (u ++ a :: b :: v) < weight w →
    value (u ++ a :: b :: v) = (rules a b).eval (fun t => value (u ++ t ++ v))

/-- The local test for independence of the first step. -/
def FirstRewritesAgree {V : Type*} [AddCommMonoid V] [Module K V]
    (rules : Rules n K) (weight : Word n → Nat) (value : Word n → V) : Prop :=
  ∀ w : Word n, RewritesBelow rules weight value w →
    ∀ (u v u' v' : Word n) (a b a' b' : Fin n), a < b → a' < b' →
      w = u ++ a :: b :: v → w = u' ++ a' :: b' :: v' →
      (rules a b).eval (fun t => value (u ++ t ++ v)) =
        (rules a' b').eval (fun t => value (u' ++ t ++ v'))

private structure RiseAt (w : Word n) where
  pre : Word n
  post : Word n
  a : Fin n
  b : Fin n
  increasing : a < b
  word_eq : w = pre ++ a :: b :: post

private noncomputable def chooseRise (w : Word n) (h : ¬ Descending w) : RiseAt w :=
  Classical.choice (by
    rcases descending_or_rise w with hd | ⟨u, v, a, b, hab, hw⟩
    · exact (h hd).elim
    · exact ⟨⟨u, v, a, b, hab, hw⟩⟩)

private def evalOn {V : Type*} [AddCommMonoid V] [Module K V] :
    (terms : WeightedSupport (Fin n) K) → (∀ t ∈ terms, V) → V
  | [], _ => 0
  | t :: ts, f => t.2 • f t List.mem_cons_self + evalOn ts (fun s hs => f s (List.mem_cons_of_mem t hs))

private theorem evalOn_eq_eval {V : Type*} [AddCommMonoid V] [Module K V]
    (terms : WeightedSupport (Fin n) K) (f : ∀ t ∈ terms, V) (g : Word n → V)
    (h : ∀ t ht, f t ht = g t.1) : evalOn terms f = terms.eval g := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    change t.2 • f t List.mem_cons_self + evalOn ts (fun s hs => f s (List.mem_cons_of_mem t hs)) =
      t.2 • g t.1 + eval ts g
    rw [h, ih _ (fun _ _ => h _ _)]

private noncomputable def normalFormStep (rules : Rules n K) (weight : Word n → Nat)
    (dec : WeightsDecrease rules weight) (w : Word n)
    (rec : ∀ v, weight v < weight w → Parameters.OrderedCoefficients n K) :
    Parameters.OrderedCoefficients n K := by
  classical
  exact if hw : Descending w then Parameters.orderedCoefficient w else
    let r := chooseRise w hw
    evalOn (rules r.a r.b) fun t ht =>
      rec (r.pre ++ t.1 ++ r.post) ((dec r.pre r.post r.a r.b r.increasing t ht).trans_le
        (le_of_eq (congrArg weight r.word_eq.symm)))

/-- Choose a first rewrite and recurse on every word in its finite support. -/
@[no_expose] noncomputable def normalForm (rules : Rules n K) (weight : Word n → Nat)
    (dec : WeightsDecrease rules weight) (w : Word n) : Parameters.OrderedCoefficients n K :=
  (measure weight).wf.fix (normalFormStep rules weight dec) w

theorem normalForm_of_descending (rules : Rules n K) (weight : Word n → Nat)
    (dec : WeightsDecrease rules weight) {w : Word n} (h : Descending w) :
    normalForm rules weight dec w = Finsupp.single ⟨w, h⟩ 1 := by
  classical
  unfold normalForm
  rw [WellFounded.fix_eq]
  simp only [normalFormStep, dite_eq_left h, Parameters.orderedCoefficient]

private theorem normalForm_at_rise (rules : Rules n K) (weight : Word n → Nat)
    (dec : WeightsDecrease rules weight) {w : Word n} (hw : ¬ Descending w) :
    ∃ (u v : Word n) (a b : Fin n), a < b ∧ w = u ++ a :: b :: v ∧
      normalForm rules weight dec w =
        (rules a b).eval (fun t => normalForm rules weight dec (u ++ t ++ v)) := by
  let r := chooseRise w hw
  refine ⟨r.pre, r.post, r.a, r.b, r.increasing, r.word_eq, ?_⟩
  conv_lhs => unfold normalForm; rw [WellFounded.fix_eq]
  simp only [normalFormStep, dite_eq_right hw]
  exact evalOn_eq_eval _ _ _ (fun _ _ => rfl)

/-- If every local ambiguity agrees assuming smaller rewrite equations,
the chosen normalizer obeys every contextual rewrite. -/
theorem normalForm_rewrite_of_first_agreement (rules : Rules n K) (weight : Word n → Nat)
    (dec : WeightsDecrease rules weight)
    (agree : FirstRewritesAgree rules weight (normalForm rules weight dec)) :
    ∀ (u v : Word n) (a b : Fin n), a < b →
      normalForm rules weight dec (u ++ a :: b :: v) =
        (rules a b).eval (fun t => normalForm rules weight dec (u ++ t ++ v)) := by
  have allRules (w : Word n) :
      ∀ (u v : Word n) (a b : Fin n), a < b → w = u ++ a :: b :: v →
        normalForm rules weight dec w =
          (rules a b).eval (fun t => normalForm rules weight dec (u ++ t ++ v)) := by
    induction w using (measure weight).wf.induction with
    | h w ih =>
      intro u v a b hab hw
      have hnd : ¬ Descending w := fun h =>
        (descending_iff_irreducible w).mp h _ (hw ▸ SupportStep.swap u v hab)
      obtain ⟨u', v', a', b', hab', hw', eq⟩ := normalForm_at_rise rules weight dec hnd
      refine eq.trans (agree w ?_ u' v' u v a' b' a b hab' hab hw' hw)
      intro left right i j hij hlt
      exact ih _ hlt left right i j hij rfl
  exact fun u v a b hab => allRules _ u v a b hab rfl

/-- Disjoint marked pairs satisfy the first-rewrite test, independently
of the coefficients and sizes of the two supports. -/
theorem disjoint_eq_of_rewritesBelow {V : Type*} [AddCommMonoid V] [Module K V]
    (rules : Rules n K) (weight : Word n → Nat) (dec : WeightsDecrease rules weight)
    (value : Word n → V) (pre mid post : Word n) (a b c d : Fin n)
    (hab : a < b) (hcd : c < d)
    (below : RewritesBelow rules weight value (pre ++ a :: b :: (mid ++ c :: d :: post))) :
    (rules a b).eval (fun t => value (pre ++ t ++ (mid ++ c :: d :: post))) =
      (rules c d).eval (fun t => value ((pre ++ a :: b :: mid) ++ t ++ post)) := by
  have hleft t (ht : t ∈ rules a b) :=
    below (pre ++ t.1 ++ mid) post c d hcd (by
      simpa only [List.append_assoc] using dec pre (mid ++ c :: d :: post) a b hab t ht)
  have hright t (ht : t ∈ rules c d) :=
    below pre (mid ++ t.1 ++ post) a b hab (by
      simpa only [List.append_assoc, List.cons_append] using
        dec (pre ++ a :: b :: mid) post c d hcd t ht)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    disjoint_contextual_evaluations_agree (rules a b) (rules c d) pre mid post [a, b] [c, d]
      value
      (fun t ht => by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hleft t ht)
      (fun t ht => by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hright t ht)

end DiffusionAlgebras.WeightedSupport
