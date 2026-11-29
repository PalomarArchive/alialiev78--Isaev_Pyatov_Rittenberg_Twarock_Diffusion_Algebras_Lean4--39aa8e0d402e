module

public import DiffusionAlgebras.Blending
public import DiffusionAlgebras.DiamondPBW
import Mathlib.Tactic.Module

/-! The example (4.9)–(4.10), with one active first generator and every
inactive generator in its own block. -/

@[expose] public section

namespace DiffusionAlgebras

variable {n : Nat} {K : Type*} [Field K]

/-- The forward coefficients, and the reverse coefficients incident to
the active index 0, are given by `rate`. Other reverse coefficients vanish. -/
def singleSourceStar (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K) :
    Parameters (Fin (n + 1)) K where
  x i := if i = 0 then x₀ else 0
  g i j := if i ≠ 0 ∧ j ≠ 0 ∧ j < i then 0 else rate i j

theorem singleSourceStar_forwardNonzero (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K)
    (h : ∀ a b, a < b → rate a b ≠ 0) : (singleSourceStar x₀ rate).ForwardNonzero := by
  intro a b hab
  simpa only [singleSourceStar, not_lt_of_gt hab, and_false, ite_false] using h a b hab

theorem singleSourceStar_diamond (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K) :
    (singleSourceStar x₀ rate).Diamond := by
  intro a b c hab hbc
  have hb : b ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le a)) (h ▸ hab)
  have hc : c ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le b)) (h ▸ hbc)
  simp only [Parameters.triangle, Triangle.Diamond, singleSourceStar, hb, hc, ite_false,
    ne_eq, not_false_eq_true, true_and, hbc, ite_true, mul_zero, zero_mul, and_self]

/-- The presentation is the blend of the blocks `{0, i}` with one
inactive generator each. -/
theorem singleSourceStar_blend_singletons (x₀ : K) (hx₀ : x₀ ≠ 0)
    (rate : Fin (n + 1) → Fin (n + 1) → K) :
    (singleSourceStar x₀ rate).blend id = singleSourceStar x₀ rate := by
  apply Parameters.blend_eq_self_of_crossBlockReverseZero
  intro a b hab ha hb _
  change (if a = 0 then x₀ else 0) = 0 at ha
  change (if b = 0 then x₀ else 0) = 0 at hb
  have han : a ≠ 0 := by
    intro h
    exact hx₀ (by simpa only [h, ite_true] using ha)
  have hbn : b ≠ 0 := by
    intro h
    exact hx₀ (by simpa only [h, ite_true] using hb)
  exact ite_eq_left ⟨hbn, han, hab⟩

theorem singleSourceStar_mixed_relation (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K)
    {a : Fin (n + 1)} (ha : 0 < a) :
    let p := singleSourceStar x₀ rate
    rate 0 a • (p.generator 0 * p.generator a) -
      rate a 0 • (p.generator a * p.generator 0) = -x₀ • p.generator a := by
  let p := singleSourceStar x₀ rate
  have hforward : p.g 0 a = rate 0 a := by simp [p, singleSourceStar]
  have hreverse : p.g a 0 = rate a 0 := by simp [p, singleSourceStar]
  have hzero : p.x a = 0 := by simp [p, singleSourceStar, ne_of_gt ha]
  have hsource : p.x 0 = x₀ := by simp [p, singleSourceStar]
  have h := p.satisfiesRelations_generator ha
  unfold Parameters.relationLeft Parameters.relationRight at h
  rw [hforward, hreverse, hzero, hsource] at h
  change _ = -x₀ • p.generator a
  rw [h]
  module

theorem singleSourceStar_inactive_product (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K)
    {a b : Fin (n + 1)} (ha : a ≠ 0) (hab : a < b) (h : rate a b ≠ 0) :
    let p := singleSourceStar x₀ rate
    p.generator a * p.generator b = 0 := by
  let p := singleSourceStar x₀ rate
  have hb : b ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le a)) (h ▸ hab)
  have hforward : p.g a b = rate a b := by simp [p, singleSourceStar, not_lt_of_gt hab]
  have hreverse : p.g b a = 0 := by simp [p, singleSourceStar, ha, hb, hab]
  have hxa : p.x a = 0 := by simp [p, singleSourceStar, ha]
  have hxb : p.x b = 0 := by simp [p, singleSourceStar, hb]
  change p.generator a * p.generator b = 0
  rw [p.generator_rewrite hab (hforward ▸ h), hreverse, hxa, hxb]
  simp only [zero_div]
  module

/-- PBW for the explicit example, for all forward-nonzero supplied rates. -/
noncomputable def singleSourceStar_pbwBasis (x₀ : K) (rate : Fin (n + 1) → Fin (n + 1) → K)
    (h : ∀ a b, a < b → rate a b ≠ 0) :
    Module.Basis {w : Word (n + 1) // Descending w} K (singleSourceStar x₀ rate).Presented :=
  (singleSourceStar x₀ rate).pbwBasis
    (singleSourceStar_forwardNonzero x₀ rate h) (singleSourceStar_diamond x₀ rate)

end DiffusionAlgebras
