module

public import DiffusionAlgebras.StationaryUniqueness
public import DiffusionAlgebras.DefectAndBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite aggregation of periodic nearest-neighbor exchange rates. -/

@[expose] public section

namespace DiffusionAlgebras

open scoped BigOperators

section Aggregation

variable {S B K : Type*} [Fintype S] [Fintype B] [DecidableEq S] [Field K]

/-- The rates of all bonds that effect the same transition add together. -/
def bondRate (swap : B → S → S) (rate : B → S → K) (u v : S) : K :=
  ∑ b, if swap b u = v then rate b u else 0

theorem bondRate_stationary_iff
    (swap : B → S → S) (rate : B → S → K)
    (hswap : ∀ b, Function.Involutive (swap b)) (w : S → K) :
    FiniteStationary (bondRate swap rate) w ↔ ∀ v,
      ∑ b, (rate b v * w v - rate b (swap b v) * w (swap b v)) = 0 := by
  have incoming (v : S) :
      (∑ u, bondRate swap rate u v * w u) =
        ∑ b, rate b (swap b v) * w (swap b v) := by
    simp only [bondRate, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    funext b
    have heq (u : S) : swap b u = v ↔ u = swap b v :=
      ⟨fun h => by rw [← h, hswap b u], fun h => by rw [h, hswap b v]⟩
    simp [heq, ite_mul]
  have outgoing (v : S) :
      (∑ u, bondRate swap rate v u) = ∑ b, rate b v := by
    unfold bondRate
    rw [Finset.sum_comm]
    simp
  simp only [FiniteStationary, incoming, outgoing, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sub_eq_zero]
  exact forall_congr' fun _ => eq_comm

end Aggregation

section Swaps

variable {I K : Type*} [Field K]

/-- Exchange the adjacent entries starting at a zero-based list index.
Indices with no following entry do nothing. -/
def lineSwap : ℕ → List I → List I
  | 0, a :: b :: tail => b :: a :: tail
  | n + 1, a :: tail => a :: lineSwap n tail
  | _, w => w

def lineRate (g : I → I → K) : ℕ → List I → K
  | 0, a :: b :: _ => g a b
  | n + 1, _ :: tail => lineRate g n tail
  | _, _ => 0

theorem lineSwap_involutive (n : ℕ) : Function.Involutive (lineSwap (I := I) n) := by
  intro w
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons a tail => cases tail <;> rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a tail => exact congrArg (List.cons a) (ih tail)

theorem perm_lineSwap (n : ℕ) (w : List I) : (lineSwap n w).Perm w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact .refl _
    | cons a tail =>
      cases tail with
      | nil => exact .refl _
      | cons b post => exact .swap a b post
  | succ n ih =>
    cases w with
    | nil => exact .refl _
    | cons a tail => exact .cons a (ih tail)

theorem lineSwap_at_prefix (pre post : List I) (a b : I) :
    lineSwap pre.length (pre ++ a :: b :: post) = pre ++ b :: a :: post := by
  induction pre with
  | nil => rfl
  | cons i pre ih => exact congrArg (List.cons i) ih

theorem lineRate_at_prefix (g : I → I → K) (pre post : List I) (a b : I) :
    lineRate g pre.length (pre ++ a :: b :: post) = g a b := by
  induction pre with
  | nil => rfl
  | cons i pre ih => exact ih

/-- Exchange the two endpoint entries, leaving the middle unchanged. -/
def wrapSwap : List I → List I
  | [] => []
  | a :: tail =>
    match tail.reverse with
    | [] => [a]
    | b :: mid => b :: mid.reverse ++ [a]

/-- The directed periodic bond is ordered from the last to the first site. -/
def wrapRate (g : I → I → K) : List I → K
  | [] => 0
  | a :: tail =>
    match tail.reverse with
    | [] => 0
    | b :: _ => g b a

theorem wrapSwap_append (a b : I) (middle : List I) :
    wrapSwap (a :: middle ++ [b]) = b :: middle ++ [a] := by
  simp [wrapSwap, List.reverse_append, List.cons_append]

theorem wrapRate_append (g : I → I → K) (a b : I) (middle : List I) :
    wrapRate g (a :: middle ++ [b]) = g b a := by
  simp [wrapRate, List.reverse_append, List.cons_append]

theorem wrapSwap_involutive : Function.Involutive (wrapSwap (I := I)) := by
  intro w
  rcases w with _ | ⟨a, tail⟩
  · rfl
  induction tail using List.reverseRecOn with
  | nil => rfl
  | append_singleton middle b _ =>
    change wrapSwap (wrapSwap ((a :: middle) ++ [b])) = (a :: middle) ++ [b]
    rw [wrapSwap_append, wrapSwap_append]

theorem perm_wrapSwap (w : List I) : (wrapSwap w).Perm w := by
  rcases w with _ | ⟨a, tail⟩
  · exact .refl _
  induction tail using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton middle b _ =>
    change (wrapSwap ((a :: middle) ++ [b])).Perm ((a :: middle) ++ [b])
    rw [wrapSwap_append]
    simp only [List.cons_append]
    exact (List.perm_append_comm (l₁ := b :: middle) (l₂ := [a])).trans
      (List.Perm.cons a (List.perm_append_comm (l₁ := [b]) (l₂ := middle)))

end Swaps

section FindBalance

variable {I K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Outgoing minus incoming flux at a single adjacent bond. -/
def lineFlux (g : I → I → K) (weight : List I → K) (n : ℕ) (w : List I) : K :=
  lineRate g n w * weight w - lineRate g n (lineSwap n w) * weight (lineSwap n w)

theorem bulkBalance_eq_sum_lineFlux (g : I → I → K) (D : I → A)
    (weight : A →ₗ[K] K) (initial : A) (w : List I) :
    bulkBalance g D weight initial w =
      ∑ n ∈ Finset.range w.length,
        lineFlux g (fun u => weight (initial * wordProduct D u)) n w := by
  induction w generalizing initial with
  | nil => simp [bulkBalance]
  | cons a tail ih =>
    cases tail with
    | nil => simp [bulkBalance, lineFlux, lineRate, lineSwap]
    | cons b post =>
      rw [bulkBalance, ih, show (a :: b :: post).length = (b :: post).length + 1 from rfl,
        Finset.sum_range_succ']
      simp only [lineFlux, lineRate, lineSwap, wordProduct, List.map_cons, List.prod_cons,
        mul_assoc]
      ring

end FindBalance

section RingSector

variable {I K : Type*} [DecidableEq I] [Field K]

/-- The periodic bond is `none`. An interior bond is `some i`; the
terminal index has a zero rate, so it cannot add a spurious transition. -/
abbrev RingBond (prototype : List I) := Option (Fin prototype.length)

def ringBondSwap (prototype : List I) :
    RingBond prototype → ↥(permutationSector prototype) → ↥(permutationSector prototype)
  | none, a =>
    ⟨wrapSwap a.val, mem_permutationSector.mpr
      ((perm_wrapSwap a.val).trans (mem_permutationSector.mp a.property))⟩
  | some i, a =>
    ⟨lineSwap i.val a.val, mem_permutationSector.mpr
      ((perm_lineSwap i.val a.val).trans (mem_permutationSector.mp a.property))⟩

def ringBondIntensity (prototype : List I) (g : I → I → K) :
    RingBond prototype → ↥(permutationSector prototype) → K
  | none, a => wrapRate g a.val
  | some i, a => lineRate g i.val a.val

theorem ringBondSwap_involutive (prototype : List I) (i : RingBond prototype) :
    Function.Involutive (ringBondSwap prototype i) := by
  intro a
  cases i with
  | none => exact Subtype.ext (wrapSwap_involutive a.val)
  | some i => exact Subtype.ext (lineSwap_involutive i.val a.val)

/-- The finite rate matrix on a fixed-multiplicity sector of the periodic chain. -/
def periodicRate (prototype : List I) (g : I → I → K) :=
  bondRate (ringBondSwap prototype) (ringBondIntensity prototype g)

variable {A : Type*} [Ring A] [Algebra K A]

/-- The trace weights satisfy exact finite-state stationarity on the periodic
sector, with all exchange bonds aggregated in its rate table. -/
theorem periodic_trace_stationary [NeZero (2 : K)] (prototype : List I)
    (g : I → I → K) (D X : I → A) (trace : A →ₗ[K] K)
    (hcyc : ∀ u v, trace (u * v) = trace (v * u)) (hrel : AuxiliaryMatrixRelations g D X) :
    FiniteStationary (periodicRate prototype g)
      (fun v => trace (wordProduct D v.val)) := by
  rw [periodicRate, bondRate_stationary_iff _ _ (ringBondSwap_involutive prototype)]
  intro v
  have hlen : v.val.length = prototype.length := (mem_permutationSector.mp v.property).length_eq
  rw [Fintype.sum_option]
  have hline :
      (∑ n : Fin prototype.length, lineFlux g (fun w => trace (wordProduct D w)) n.val v.val) =
        bulkBalance g D trace 1 v.val := by
    rw [bulkBalance_eq_sum_lineFlux]
    simp only [one_mul, hlen]
    exact Fin.sum_univ_eq_sum_range
      (fun n => lineFlux g (fun w => trace (wordProduct D w)) n v.val) prototype.length
  simp only [ringBondIntensity, ringBondSwap]
  change (wrapRate g v.val * trace (wordProduct D v.val) -
      wrapRate g (wrapSwap v.val) * trace (wordProduct D (wrapSwap v.val))) +
    (∑ n : Fin prototype.length, lineFlux g (fun w => trace (wordProduct D w)) n.val v.val) = 0
  rw [hline, add_comm]
  obtain ⟨w, _⟩ := v
  rcases w with _ | ⟨a, tail⟩
  · simp [bulkBalance, wrapRate, wrapSwap]
  induction tail using List.reverseRecOn with
  | nil => simp [bulkBalance, wrapRate, wrapSwap]
  | append_singleton middle b _ =>
    simpa only [List.cons_append] using
      (by
        rw [wrapRate_append, wrapSwap_append, wrapRate_append]
        exact auxiliaryMatrix_periodic_balance g D X trace hcyc hrel a b middle :
        bulkBalance g D trace 1 (a :: middle ++ [b]) +
          (wrapRate g (a :: middle ++ [b]) * trace (wordProduct D (a :: middle ++ [b])) -
            wrapRate g (wrapSwap (a :: middle ++ [b])) *
              trace (wordProduct D (wrapSwap (a :: middle ++ [b])))) = 0)

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq I] [IsStrictOrderedRing K] in
private theorem lineRate_nonneg (g : I → I → K) (hg : ∀ a b, 0 ≤ g a b)
    (n : ℕ) (w : List I) : 0 ≤ lineRate g n w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact le_refl _
    | cons a tail =>
      cases tail with
      | nil => exact le_refl _
      | cons b tail => exact hg a b
  | succ n ih =>
    cases w with
    | nil => exact le_refl _
    | cons a tail => exact ih tail

omit [DecidableEq I] [IsStrictOrderedRing K] in
private theorem wrapRate_nonneg (g : I → I → K) (hg : ∀ a b, 0 ≤ g a b)
    (w : List I) : 0 ≤ wrapRate g w := by
  cases w with
  | nil => exact le_refl _
  | cons a tail => cases h : tail.reverse <;> simp only [wrapRate, h, le_refl, hg]

omit [IsStrictOrderedRing K] in
private theorem ringBondIntensity_nonneg (prototype : List I) (g : I → I → K)
    (hg : ∀ a b, 0 ≤ g a b) (i : RingBond prototype) (v : ↥(permutationSector prototype)) :
    0 ≤ ringBondIntensity prototype g i v := by
  cases i
  · exact wrapRate_nonneg g hg v.val
  · exact lineRate_nonneg g hg _ v.val

theorem periodicRate_nonneg (prototype : List I) (g : I → I → K)
    (hg : ∀ a b, 0 ≤ g a b) (u v : ↥(permutationSector prototype)) :
    0 ≤ periodicRate prototype g u v := by
  unfold periodicRate bondRate
  apply Finset.sum_nonneg
  intro i _
  split
  · exact ringBondIntensity_nonneg prototype g hg i u
  · exact le_refl _

/-- Strictly positive exchanges between different species make the
aggregated ring rates irreducible on each finite multiplicity sector. -/
theorem periodicRate_irreducible (prototype : List I) (g : I → I → K)
    (hg : ∀ a b, 0 ≤ g a b) (hp : ∀ a b, a ≠ b → 0 < g a b) :
    RatesIrreducible (periodicRate prototype g) := by
  apply permutationSector_irreducible_of_positive_swaps
  intro pre post a b hne hu hv
  let u : ↥(permutationSector prototype) := ⟨pre ++ a :: b :: post, hu⟩
  let v : ↥(permutationSector prototype) := ⟨pre ++ b :: a :: post, hv⟩
  have hlen := (mem_permutationSector.mp hu).length_eq
  simp only [List.length_append, List.length_cons] at hlen
  let i : RingBond prototype := some ⟨pre.length, by omega⟩
  have hs : ringBondSwap prototype i u = v := Subtype.ext (lineSwap_at_prefix pre post a b)
  have hr : ringBondIntensity prototype g i u = g a b := lineRate_at_prefix g pre post a b
  change 0 < periodicRate prototype g u v
  have hbound : (if ringBondSwap prototype i u = v then ringBondIntensity prototype g i u else 0) ≤
      periodicRate prototype g u v := by
    unfold periodicRate bondRate
    apply Finset.single_le_sum
      (f := fun b => if ringBondSwap prototype b u = v then ringBondIntensity prototype g b u else 0)
      _ (Finset.mem_univ i)
    intro j _
    split
    · exact ringBondIntensity_nonneg prototype g hg j u
    · exact le_refl _
  rw [ite_eq_left hs, hr] at hbound
  exact lt_of_lt_of_le (hp a b hne) hbound

/-- Under irreducibility, two representations of (1.2) giving nonzero
nonnegative trace weights on the same ring sector differ by one positive
overall factor. -/
theorem periodic_trace_proportional [NeZero (2 : K)] {A' : Type*} [Ring A'] [Algebra K A']
    (prototype : List I) (g : I → I → K) (D X : I → A) (D' X' : I → A')
    (trace : A →ₗ[K] K) (trace' : A' →ₗ[K] K)
    (hcyc : ∀ u v, trace (u * v) = trace (v * u)) (hcyc' : ∀ u v, trace' (u * v) = trace' (v * u))
    (hrel : AuxiliaryMatrixRelations g D X) (hrel' : AuxiliaryMatrixRelations g D' X')
    (hg : ∀ a b, 0 ≤ g a b) (hi : RatesIrreducible (periodicRate prototype g))
    (hn : ∀ v : ↥(permutationSector prototype), 0 ≤ trace (wordProduct D v.val))
    (hn' : ∀ v : ↥(permutationSector prototype), 0 ≤ trace' (wordProduct D' v.val))
    (hzero : ∃ v : ↥(permutationSector prototype), trace (wordProduct D v.val) ≠ 0)
    (hzero' : ∃ v : ↥(permutationSector prototype), trace' (wordProduct D' v.val) ≠ 0) :
    ∃ c : K, 0 < c ∧ ∀ v : ↥(permutationSector prototype),
      trace (wordProduct D v.val) = c * trace' (wordProduct D' v.val) :=
  stationary_proportional_of_irreducible (periodicRate_nonneg prototype g hg) hi
    (periodic_trace_stationary prototype g D X trace hcyc hrel)
    (periodic_trace_stationary prototype g D' X' trace' hcyc' hrel') hn hn' hzero hzero'

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem exists_nonzero_trace_weight (prototype : List I)
    (E : I → A) (u : A →ₗ[K] K)
      (h : matrixProductPartition (permutationSector prototype) E u ≠ 0) :
      ∃ w : ↥(permutationSector prototype), u (wordProduct E w.val) ≠ 0 := by
  by_contra hnone
  apply h
  unfold matrixProductPartition
  refine Finset.sum_eq_zero fun w hw => ?_
  by_contra hnz
  exact hnone ⟨⟨w, hw⟩, hnz⟩

/-- Normalizing two nonnegative trace representations of an irreducible
ring sector with nonzero partition functions gives the same probability. -/
theorem periodic_trace_normalized_eq [NeZero (2 : K)] {A' : Type*} [Ring A'] [Algebra K A']
    (prototype : List I) (g : I → I → K) (D X : I → A) (D' X' : I → A')
    (trace : A →ₗ[K] K) (trace' : A' →ₗ[K] K)
    (hcyc : ∀ u v, trace (u * v) = trace (v * u)) (hcyc' : ∀ u v, trace' (u * v) = trace' (v * u))
    (hrel : AuxiliaryMatrixRelations g D X) (hrel' : AuxiliaryMatrixRelations g D' X')
    (hg : ∀ a b, 0 ≤ g a b) (hi : RatesIrreducible (periodicRate prototype g))
    (hn : ∀ v : ↥(permutationSector prototype), 0 ≤ trace (wordProduct D v.val))
    (hn' : ∀ v : ↥(permutationSector prototype), 0 ≤ trace' (wordProduct D' v.val))
    (hz : matrixProductPartition (permutationSector prototype) D trace ≠ 0)
    (hz' : matrixProductPartition (permutationSector prototype) D' trace' ≠ 0)
    (v : ↥(permutationSector prototype)) :
    normalizedMatrixProduct (permutationSector prototype) D trace (wordProduct D v.val) =
      normalizedMatrixProduct (permutationSector prototype) D' trace' (wordProduct D' v.val) := by
  obtain ⟨c, hcp, hc⟩ := periodic_trace_proportional prototype g D X D' X' trace trace'
    hcyc hcyc' hrel hrel' hg hi hn hn' (exists_nonzero_trace_weight prototype D trace hz)
    (exists_nonzero_trace_weight prototype D' trace' hz')
  have hcZ : matrixProductPartition (permutationSector prototype) D trace =
      c * matrixProductPartition (permutationSector prototype) D' trace' := by
    unfold matrixProductPartition
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w hw => hc ⟨w, hw⟩
  rw [normalizedMatrixProduct_apply, normalizedMatrixProduct_apply, hc v, hcZ]
  exact mul_div_mul_left _ _ hcp.ne'

end RingSector

end DiffusionAlgebras
