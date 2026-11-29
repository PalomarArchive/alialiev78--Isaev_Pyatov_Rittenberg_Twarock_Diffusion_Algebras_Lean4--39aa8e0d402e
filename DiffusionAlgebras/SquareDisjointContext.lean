module

public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Basic

/-!
# Disjoint reductions with finite support

The quadratic square term in §5 of Isaev–Pyatov–Rittenberg adds one
replacement word to a rule. Disjointness is independent of the size
of each rule's finite support.
-/

@[expose] public section

namespace DiffusionAlgebras

/-- Replacement words paired with their coefficients. -/
abbrev WeightedSupport (I K : Type*) := List (List I × K)

namespace WeightedSupport

/-- One finite replacement for each ordered pair of generators. -/
abbrev Rules (n : Nat) (K : Type*) := Fin n → Fin n → WeightedSupport (Fin n) K

variable {I K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Apply a finite linear combination of replacements to a word evaluation. -/
def eval (terms : WeightedSupport I K) (value : List I → V) : V :=
  match terms with
  | [] => 0
  | (w, c) :: tail => c • value w + eval tail value

theorem eval_congr (terms : WeightedSupport I K) {value value' : List I → V}
    (h : ∀ t ∈ terms, value t.1 = value' t.1) :
    terms.eval value = terms.eval value' := by
  induction terms with
  | nil => rfl
  | cons t tail ih =>
      have head := h t List.mem_cons_self
      have rest := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      change t.2 • value t.1 + eval tail value = t.2 • value' t.1 + eval tail value'
      rw [head, rest]

private theorem eval_add (terms : WeightedSupport I K) (f g : List I → V) :
    terms.eval (fun w => f w + g w) = terms.eval f + terms.eval g := by
  induction terms with
  | nil => exact (zero_add (0 : V)).symm
  | cons t tail ih =>
      change t.2 • (f t.1 + g t.1) + eval tail (fun w => f w + g w) =
        t.2 • f t.1 + eval tail f + (t.2 • g t.1 + eval tail g)
      rw [smul_add, ih, add_add_add_comm]

private theorem eval_smul (terms : WeightedSupport I K) (c : K) (f : List I → V) :
    terms.eval (fun w => c • f w) = c • terms.eval f := by
  induction terms with
  | nil => exact (smul_zero c).symm
  | cons t tail ih =>
      change t.2 • (c • f t.1) + eval tail (fun w => c • f w) =
        c • (t.2 • f t.1 + eval tail f)
      rw [ih, smul_add, smul_comm]

private theorem eval_zero (terms : WeightedSupport I K) :
    terms.eval (fun _ => (0 : V)) = 0 := by
  induction terms with
  | nil => rfl
  | cons t tail ih =>
      change t.2 • (0 : V) + eval tail (fun _ => 0) = 0
      rw [smul_zero, zero_add, ih]

/-- The two finite sums over replacement choices can be interchanged. -/
theorem eval_commute (left right : WeightedSupport I K) (f : List I → List I → V) :
    left.eval (fun u => right.eval (fun v => f u v)) =
      right.eval (fun v => left.eval (fun u => f u v)) := by
  induction left with
  | nil => exact (eval_zero right).symm
  | cons t tail ih =>
      change t.2 • right.eval (fun v => f t.1 v) + eval tail (fun u => right.eval (f u)) =
        right.eval (fun v => t.2 • f t.1 v + eval tail (fun u => f u v))
      rw [eval_add, eval_smul, ih]

/-- Agreement of two disjoint first rewrites, provided the other rewrite can
still be made in every term produced by either first rewrite. -/
theorem disjoint_contextual_evaluations_agree
    (left right : WeightedSupport I K) (pre mid post u v : List I) (value : List I → V)
    (hleft : ∀ t ∈ left, value (pre ++ t.1 ++ mid ++ v ++ post) =
      right.eval (fun w => value (pre ++ t.1 ++ mid ++ w ++ post)))
    (hright : ∀ t ∈ right, value (pre ++ u ++ mid ++ t.1 ++ post) =
      left.eval (fun w => value (pre ++ w ++ mid ++ t.1 ++ post))) :
    left.eval (fun w => value (pre ++ w ++ mid ++ v ++ post)) =
      right.eval (fun w => value (pre ++ u ++ mid ++ w ++ post)) := by
  calc
    _ = left.eval (fun w => right.eval (fun z => value (pre ++ w ++ mid ++ z ++ post))) :=
      left.eval_congr hleft
    _ = right.eval (fun z => left.eval (fun w => value (pre ++ w ++ mid ++ z ++ post))) :=
      eval_commute left right (fun w z => value (pre ++ w ++ mid ++ z ++ post))
    _ = _ := (right.eval_congr hright).symm

end WeightedSupport
end DiffusionAlgebras
