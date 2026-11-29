module

public import DiffusionAlgebras.DiamondPBW
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! The faithful left regular representation in §1 of
Isaev, Pyatov and Rittenberg, and its infinite dimension for nonempty alphabets. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

/-- Left multiplication gives the regular representation on the algebra itself. -/
def leftRegularRepresentation (p : Parameters (Fin n) K) :
    p.Presented →ₐ[K] Module.End K p.Presented :=
  Algebra.lmul K p.Presented

@[simp]
theorem leftRegularRepresentation_apply (p : Parameters (Fin n) K) (a b : p.Presented) :
    p.leftRegularRepresentation a b = a * b :=
  rfl

theorem leftRegularRepresentation_injective (p : Parameters (Fin n) K) :
    Function.Injective p.leftRegularRepresentation :=
  Algebra.lmul_injective

/-- The monomial of a constant word is the corresponding power of its generator. -/
theorem word_replicate (p : Parameters (Fin n) K) (i : Fin n) (d : Nat) :
    p.word (List.replicate d i) = p.generator i ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.replicate_succ, word_cons, ih, pow_succ']

/-- All natural powers of each generator are independent in a diffusion algebra. -/
theorem linearIndependent_generator_powers (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (i : Fin n) :
    LinearIndependent K (fun d : Nat => p.generator i ^ d) := by
  let words (d : Nat) : {w : Word n // Descending w} :=
    ⟨List.replicate d i, by simp [Descending]⟩
  have hi : Function.Injective words := by
    intro a b heq
    simpa only [words, List.length_replicate] using
      congrArg (fun w : {w : Word n // Descending w} => w.val.length) heq
  have h := ((p.orderedWords_linearIndependent_iff_diamond hf).mpr hd).comp words hi
  have hwords : p.orderedWord ∘ words = fun d => p.generator i ^ d := by
    funext d
    exact p.word_replicate i d
  rwa [hwords] at h

/-- If there is a generator, its powers force the module underlying the
left regular representation to be infinite-dimensional. -/
theorem not_finite_of_nonempty_alphabet (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (hn : 0 < n) :
    ¬ Module.Finite K p.Presented := by
  intro hfinite
  exact Module.Finite.not_linearIndependent_of_infinite _
    (p.linearIndependent_generator_powers hf hd ⟨0, hn⟩)

/-- A diffusion algebra on a nonempty alphabet has a faithful
infinite-dimensional representation. -/
theorem exists_faithful_infiniteDimensional_representation (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) (hn : 0 < n) :
    ∃ ρ : p.Presented →ₐ[K] Module.End K p.Presented,
      Function.Injective ρ ∧ ¬ Module.Finite K p.Presented :=
  ⟨p.leftRegularRepresentation, p.leftRegularRepresentation_injective,
    p.not_finite_of_nonempty_alphabet hf hd hn⟩

end DiffusionAlgebras.Parameters
