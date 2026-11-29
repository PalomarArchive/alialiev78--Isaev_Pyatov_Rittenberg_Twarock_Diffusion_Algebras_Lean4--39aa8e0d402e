module

public import DiffusionAlgebras.Blending
public import DiffusionAlgebras.GlobalActive
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! The restriction to the active indices in Lemma 3.4(1) of
Pyatov and Twarock. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

/-- Generators with nonzero linear coefficient, the set `I` of (16). -/
abbrev Active (p : Parameters I K) := {i : I // p.x i ≠ 0}

def activeCore (p : Parameters I K) : Parameters p.Active K :=
  p.restrictAlphabet (fun i => p.x i ≠ 0)

theorem activeCore_forwardNonzero (p : Parameters I K) (hf : p.ForwardNonzero) :
    p.activeCore.ForwardNonzero :=
  fun a b hab => hf a.val b.val hab

theorem activeCore_diamond (p : Parameters I K) (hd : p.Diamond) :
    p.activeCore.Diamond :=
  fun a b c hab hbc => hd a.val b.val c.val hab hbc

/-- For at least three active generators in any finite ordered alphabet,
their restriction is one of the two pure A families. -/
theorem activeCore_pureA [Finite I] [CharZero K] (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    {a b c : p.Active} (hab : a < b) (hbc : b < c) :
    p.activeCore.PureAI ∨ p.activeCore.PureAII := by
  classical
  let _ : Fintype p.Active := Fintype.ofFinite _
  let all : Finset p.Active := Finset.univ
  have hne : all.Nonempty := ⟨a, Finset.mem_univ a⟩
  let o := all.min' hne
  have hleast (i : p.Active) : o ≤ i := all.min'_le i (Finset.mem_univ i)
  exact (p.activeCore.diamond_iff_pureA hleast ((hleast a).trans_lt hab) hbc
    (p.activeCore_forwardNonzero hf) (fun i => i.property)).mp (p.activeCore_diamond hd)

end DiffusionAlgebras.Parameters
