module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import DiffusionAlgebras.MatrixProductStates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Stationary weights in a finite communicating class

The representation-independence of nonnegative matrix-product weights
in §1 of Isaev–Pyatov–Rittenberg holds on a finite sector when every
configuration can reach every other one along positive-rate updates.
Here we prove the proportionality statement for arbitrary finite rates.
-/

@[expose] public section

namespace DiffusionAlgebras

variable {S K : Type*} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped BigOperators

/-- Balance of incoming and outgoing weights for a finite rate table. -/
def FiniteStationary (q : S → S → K) (w : S → K) : Prop :=
  ∀ j, ∑ i, q i j * w i = (∑ i, q j i) * w j

/-- Irreducibility means directed reachability by positive-rate edges. -/
def RatesIrreducible (q : S → S → K) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < q a b) i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem FiniteStationary.scaledSub {q : S → S → K} {u v : S → K}
    (hu : FiniteStationary q u) (hv : FiniteStationary q v) (c : K) :
    FiniteStationary q (fun i => c * u i - v i) := by
  intro j
  calc
    (∑ i, q i j * (c * u i - v i)) =
        c * (∑ i, q i j * u i) - ∑ i, q i j * v i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, q j i) * (c * u j - v j) := by
      rw [hu j, hv j]
      ring

private theorem zero_at_predecessor {q : S → S → K} {w : S → K}
    (hq : ∀ i j, 0 ≤ q i j) (hw : FiniteStationary q w) (hn : ∀ i, 0 ≤ w i)
    {i j : S} (hij : 0 < q i j) (hzero : w j = 0) : w i = 0 := by
  have hz : ∑ a, q a j * w a = 0 := by rw [hw j, hzero, mul_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hq a j) (hn a))).mp hz i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hterm).resolve_left hij.ne'

/-- A nonnegative stationary weight with a zero at one state vanishes
at each state that can reach it. -/
theorem FiniteStationary.zero_of_reachable {q : S → S → K} {w : S → K}
    (hq : ∀ i j, 0 ≤ q i j) (hw : FiniteStationary q w) (hn : ∀ i, 0 ≤ w i)
    {i j : S} (hij : Relation.ReflTransGen (fun a b => 0 < q a b) i j)
    (hzero : w j = 0) : w i = 0 := by
  induction hij with
  | refl => exact hzero
  | tail _ he ih => exact ih (zero_at_predecessor hq hw hn he hzero)

/-- A nonzero nonnegative stationary weight is positive at every state
of an irreducible finite rate table. -/
theorem FiniteStationary.pos_of_irreducible {q : S → S → K} {w : S → K}
    (hq : ∀ i j, 0 ≤ q i j) (hconn : RatesIrreducible q)
    (hw : FiniteStationary q w) (hn : ∀ i, 0 ≤ w i) (hne : ∃ i, w i ≠ 0) :
    ∀ j, 0 < w j := by
  obtain ⟨i, hi⟩ := hne
  intro j
  exact lt_of_le_of_ne (hn j) fun e => hi (hw.zero_of_reachable hq hn (hconn i j) e.symm)

/-- Two nonzero nonnegative stationary weights are proportional on an
irreducible finite sector. Take a maximum of their pointwise ratio and
propagate equality backwards along positive-rate updates. -/
theorem stationary_proportional_of_irreducible {q : S → S → K} {u v : S → K}
    (hq : ∀ i j, 0 ≤ q i j) (hconn : RatesIrreducible q)
    (hu : FiniteStationary q u) (hv : FiniteStationary q v)
    (hun : ∀ i, 0 ≤ u i) (hvn : ∀ i, 0 ≤ v i)
    (hune : ∃ i, u i ≠ 0) (hvne : ∃ i, v i ≠ 0) :
    ∃ c : K, 0 < c ∧ ∀ i, u i = c * v i := by
  obtain ⟨k, hk⟩ := hvne
  have hvp := hv.pos_of_irreducible hq hconn hvn ⟨k, hk⟩
  have hup := hu.pos_of_irreducible hq hconn hun hune
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => u i / v i)
    ⟨k, Finset.mem_univ k⟩
  let c := u j / v j
  refine ⟨c, div_pos (hup j) (hvp j), fun i => ?_⟩
  have hn (a : S) : 0 ≤ c * v a - u a :=
    sub_nonneg.mpr ((div_le_iff₀ (hvp a)).mp (hj a (Finset.mem_univ a)))
  have hz : c * v j - u j = 0 := by
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hvp j).ne')
  exact (sub_eq_zero.mp ((hv.scaledSub hu c).zero_of_reachable hq hn (hconn i j) hz)).symm

/-- Normalized nonnegative stationary weights on the same irreducible
finite sector agree pointwise, independently of how the weights were
constructed. -/
theorem stationary_eq_of_irreducible_of_total_one {q : S → S → K} {u v : S → K}
    (hq : ∀ i j, 0 ≤ q i j) (hconn : RatesIrreducible q)
    (hu : FiniteStationary q u) (hv : FiniteStationary q v)
    (hun : ∀ i, 0 ≤ u i) (hvn : ∀ i, 0 ≤ v i)
    (hut : ∑ i, u i = 1) (hvt : ∑ i, v i = 1) : u = v := by
  have support (w : S → K) (hwt : ∑ i, w i = 1) : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, Finset.sum_const_zero, zero_ne_one] at hwt
  obtain ⟨c, _, hc⟩ := stationary_proportional_of_irreducible hq hconn hu hv hun hvn
    (support u hut) (support v hvt)
  have hunit : c = 1 := by
    calc
      c = c * (∑ i, v i) := by rw [hvt, mul_one]
      _ = ∑ i, u i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hc i).symm
      _ = 1 := hut
  funext i
  simpa only [hunit, one_mul] using hc i

omit [IsStrictOrderedRing K] in
/-- Positive rates in both directions at every distinct adjacent exchange
make the finite fixed-multiplicity sector communicate. Only the exchanges
along the line are needed, so the conclusion also applies to the ring. -/
theorem permutationSector_irreducible_of_positive_swaps
    {I : Type*} [DecidableEq I] (prototype : List I)
    (q : ↥(permutationSector prototype) → ↥(permutationSector prototype) → K)
    (hpositive : ∀ (pre post : List I) (a b : I) (_hne : a ≠ b)
      (hu : pre ++ a :: b :: post ∈ permutationSector prototype)
      (hv : pre ++ b :: a :: post ∈ permutationSector prototype),
      0 < q ⟨pre ++ a :: b :: post, hu⟩ ⟨pre ++ b :: a :: post, hv⟩) :
    RatesIrreducible q := by
  have step {u v : List I} (h : u.Perm v) :
      ∀ (pre : List I) (hu : pre ++ u ∈ permutationSector prototype)
        (hv : pre ++ v ∈ permutationSector prototype),
        Relation.ReflTransGen (fun a b => 0 < q a b) ⟨pre ++ u, hu⟩ ⟨pre ++ v, hv⟩ := by
    induction h with
    | nil =>
      intro pre hu hv
      exact .refl
    | cons a h ih =>
      intro pre hu hv
      simpa only [List.append_assoc, List.singleton_append] using
        ih (pre ++ [a])
          (by simpa only [List.append_assoc, List.singleton_append] using hu)
          (by simpa only [List.append_assoc, List.singleton_append] using hv)
    | swap a b post =>
      intro pre hu hv
      by_cases h : b = a
      · subst b
        exact .refl
      · exact .single (hpositive pre post b a h hu hv)
    | @trans u v w huv hvw ihuv ihvw =>
      intro pre hu hw
      have hv : pre ++ v ∈ permutationSector prototype :=
        mem_permutationSector.mpr ((huv.append_left pre).symm.trans (mem_permutationSector.mp hu))
      exact (ihuv pre hu hv).trans (ihvw pre hv hw)
  intro a b
  exact step ((mem_permutationSector.mp a.property).trans
      (mem_permutationSector.mp b.property).symm) [] a.property b.property

end DiffusionAlgebras
