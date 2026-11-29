module

public import DiffusionAlgebras.Presentation
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The fractional change of A(II) generators following equation (3.6)
in Isaev, Pyatov and Rittenberg. -/

@[expose] public section

namespace DiffusionAlgebras

variable {I K : Type*} [LinearOrder I] [Field K]

/-- The rate table of the pure A(II) relations, with zero reverse rates. -/
def pureAIIParameters (potential source : I → K) : Parameters I K :=
  ⟨fun i j => if i < j then potential i - potential j else 0, source⟩

/-- Adding a constant to the potential leaves all coefficients in (3.6) fixed. -/
theorem pureAIIParameters_addConstant (potential source : I → K) (c : K) :
    pureAIIParameters (fun i => potential i + c) source = pureAIIParameters potential source := by
  simp [pureAIIParameters, add_sub_add_right_eq_sub]

theorem pureAII_satisfiesRelations_iff {A : Type*} [Ring A] [Algebra K A]
    (potential source : I → K) (D : I → A) :
    (pureAIIParameters potential source).SatisfiesRelations D ↔
      ∀ i j, i < j →
        (potential i - potential j) • (D i * D j) = source j • D i - source i • D j := by
  constructor <;> intro h i j hij
  · simpa [Parameters.relationLeft, Parameters.relationRight, pureAIIParameters,
      hij, not_lt_of_gt hij] using h hij
  · simpa [Parameters.relationLeft, Parameters.relationRight, pureAIIParameters,
      hij, not_lt_of_gt hij] using h i j hij

/-- The fractional change of the potential parameter. -/
def aIIShiftPotential (y : K) (potential : I → K) (i : I) : K :=
  (y - potential i)⁻¹

/-- The new linear coefficient after the fractional change of potential. -/
def aIIShiftSource (y : K) (potential source : I → K) (i : I) : K :=
  source i / (y - potential i) ^ 2

/-- The translated generator in the new presentation. -/
def aIIShiftGenerators {A : Type*} [Ring A] [Algebra K A]
    (y : K) (potential source : I → K) (D : I → A) (i : I) : A :=
  D i - (source i / (y - potential i)) • 1

private theorem aIIShift_pair {A : Type*} [Ring A] [Algebra K A]
    (y p q x z : K) (U V : A) (hp : y - p ≠ 0) (hq : y - q ≠ 0) :
    ((y - p)⁻¹ - (y - q)⁻¹) •
        ((U - (x / (y - p)) • (1 : A)) * (V - (z / (y - q)) • (1 : A))) =
      (z / (y - q) ^ 2) • (U - (x / (y - p)) • (1 : A)) -
        (x / (y - p) ^ 2) • (V - (z / (y - q)) • (1 : A)) ↔
    (p - q) • (U * V) = z • U - x • V := by
  let t := (y - p)⁻¹ - (y - q)⁻¹
  let s := ((y - p) * (y - q))⁻¹
  let c := x / (y - p)
  let d := z / (y - q)
  let x' := x / (y - p) ^ 2
  let z' := z / (y - q) ^ 2
  change t • ((U - c • 1) * (V - d • 1)) = z' • (U - c • 1) - x' • (V - d • 1) ↔ _
  have ht : t = s * (p - q) := by dsimp [t, s]; field_simp; ring
  have hz : t * d + z' = s * z := by dsimp [t, d, z', s]; field_simp; ring
  have hx : x' - t * c = s * x := by dsimp [t, c, x', s]; field_simp; ring
  have hconst : t * c * d + z' * c - x' * d = 0 := by
    dsimp [t, c, d, x', z']; field_simp; ring
  let E := (p - q) • (U * V) - (z • U - x • V)
  have hdefect :
      t • ((U - c • 1) * (V - d • 1)) - (z' • (U - c • 1) - x' • (V - d • 1)) =
        s • E := by
    calc
      _ = t • (U * V) - (t * d + z') • U + (x' - t * c) • V +
          (t * c * d + z' * c - x' * d) • 1 := by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module
      _ = s • E := by
          rw [hconst, hz, hx, ht]
          dsimp [E]
          module
  have hs : s ≠ 0 := inv_ne_zero (mul_ne_zero hp hq)
  rw [← sub_eq_zero, hdefect]
  have hcancel : s • E = 0 ↔ E = 0 := by
    constructor
    · intro h
      simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_zero] using
        congrArg (fun e : A => s⁻¹ • e) h
    · intro h
      rw [h, smul_zero]
  exact hcancel.trans sub_eq_zero

/-- Substituting shifted generators transports the normalized A(II)
equations, and the transformation is reversible. -/
theorem aIIShift_satisfiesRelations_iff {A : Type*} [Ring A] [Algebra K A]
    (y : K) (potential source : I → K) (hy : ∀ i, y ≠ potential i) (D : I → A) :
    (pureAIIParameters (aIIShiftPotential y potential) (aIIShiftSource y potential source)).SatisfiesRelations
        (aIIShiftGenerators y potential source D) ↔
      (pureAIIParameters potential source).SatisfiesRelations D := by
  rw [pureAII_satisfiesRelations_iff, pureAII_satisfiesRelations_iff]
  constructor <;> intro h i j hij
  · exact (aIIShift_pair y (potential i) (potential j) (source i) (source j) (D i) (D j)
      (sub_ne_zero.mpr (hy i)) (sub_ne_zero.mpr (hy j))).mp (h i j hij)
  · exact (aIIShift_pair y (potential i) (potential j) (source i) (source j) (D i) (D j)
      (sub_ne_zero.mpr (hy i)) (sub_ne_zero.mpr (hy j))).mpr (h i j hij)

theorem aIIShift_forwardNonzero_iff (y : K) (potential source : I → K) :
    (pureAIIParameters (aIIShiftPotential y potential) (aIIShiftSource y potential source)).ForwardNonzero ↔ (pureAIIParameters potential source).ForwardNonzero := by
  have hpot (i j : I) : aIIShiftPotential y potential i = aIIShiftPotential y potential j ↔
      potential i = potential j := by
    simp [aIIShiftPotential]
  constructor <;> intro h i j hij
  · have hi := h i j hij
    simp only [pureAIIParameters, ite_eq_left hij, sub_ne_zero] at hi ⊢
    exact fun he => hi ((hpot i j).mpr he)
  · have hi := h i j hij
    simp only [pureAIIParameters, ite_eq_left hij, sub_ne_zero] at hi ⊢
    exact fun he => hi ((hpot i j).mp he)

omit [LinearOrder I] in
theorem aIIShiftSource_zero_iff (y : K) (potential source : I → K)
    (hy : ∀ i, y ≠ potential i) (i : I) :
    aIIShiftSource y potential source i = 0 ↔ source i = 0 := by
  rw [aIIShiftSource, div_eq_zero_iff]
  simp [sub_ne_zero.mpr (hy i)]

/-- The exact quadratic-linear presentations of the original and shifted
pure A(II) families are isomorphic by the displayed translations. -/
def aIIShiftEquiv (y : K) (potential source : I → K)
    (hy : ∀ i, y ≠ potential i) :
    (pureAIIParameters (aIIShiftPotential y potential) (aIIShiftSource y potential source)).Presented
       ≃ₐ[K] (pureAIIParameters potential source).Presented := by
  let p := pureAIIParameters potential source
  let q := pureAIIParameters (aIIShiftPotential y potential) (aIIShiftSource y potential source)
  let back (i : I) := q.generator i + (source i / (y - potential i)) • (1 : q.Presented)
  have hfor : q.SatisfiesRelations (aIIShiftGenerators y potential source p.generator) :=
    (aIIShift_satisfiesRelations_iff y potential source hy _).mpr p.satisfiesRelations_generator
  have hback : p.SatisfiesRelations back := by
    apply (aIIShift_satisfiesRelations_iff y potential source hy back).mp
    have heq : aIIShiftGenerators y potential source back = q.generator := by
      funext i
      simp [aIIShiftGenerators, back]
    rw [heq]
    exact q.satisfiesRelations_generator
  let forward := q.lift _ hfor
  let inverse := p.lift back hback
  refine AlgEquiv.ofAlgHom forward inverse ?_ ?_
  · apply p.hom_ext
    intro i
    change forward (inverse (p.generator i)) = p.generator i
    simp [forward, inverse, back, aIIShiftGenerators]
  · apply q.hom_ext
    intro i
    change inverse (forward (q.generator i)) = q.generator i
    simp [forward, inverse, back, aIIShiftGenerators]

@[simp]
theorem aIIShiftEquiv_generator (y : K) (potential source : I → K)
    (hy : ∀ i, y ≠ potential i) (i : I) :
    aIIShiftEquiv y potential source hy
      ((pureAIIParameters (aIIShiftPotential y potential) (aIIShiftSource y potential source)).generator i) =
    aIIShiftGenerators y potential source (pureAIIParameters potential source).generator i := by
  simp [aIIShiftEquiv]

end DiffusionAlgebras
