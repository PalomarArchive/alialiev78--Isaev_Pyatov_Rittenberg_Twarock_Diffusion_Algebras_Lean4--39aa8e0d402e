module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diffusion parameters and the cubic ambiguity

The normal order in Isaev, Pyatov and Rittenberg is decreasing. In this
file the labels 0, 1, 2 refer to three strictly increasing indices.
-/

@[expose] public section

namespace DiffusionAlgebras

structure Triangle (K : Type*) where
  g01 : K
  g02 : K
  g12 : K
  g10 : K
  g20 : K
  g21 : K
  x0 : K
  x1 : K
  x2 : K

namespace Triangle

variable {K : Type*}

def lambda01 [Sub K] (t : Triangle K) : K := t.g01 - t.g10
def lambda02 [Sub K] (t : Triangle K) : K := t.g02 - t.g20
def lambda12 [Sub K] (t : Triangle K) : K := t.g12 - t.g21

/-- Nonzero forward rates as in (2.3). -/
def ForwardNonzero [Zero K] (t : Triangle K) : Prop :=
  t.g01 ≠ 0 ∧ t.g02 ≠ 0 ∧ t.g12 ≠ 0

/-- Conditions (2.5)–(2.10) in their printed order. -/
def Diamond [Ring K] (t : Triangle K) : Prop :=
  t.x0 * t.g21 * (t.lambda02 - t.lambda01) = 0 ∧
  t.x1 * t.g20 * (t.lambda12 + t.lambda01) = 0 ∧
  t.x2 * t.g10 * (t.lambda02 - t.lambda12) = 0 ∧
  t.x1 * t.x2 * (t.lambda12 + t.g01 - t.g02) = 0 ∧
  t.x0 * t.x2 * (t.g10 - t.g21) = 0 ∧
  t.x0 * t.x1 * (t.lambda01 + t.g12 - t.g02) = 0

end Triangle

structure Parameters (I K : Type*) where
  g : I → I → K
  x : I → K

namespace Parameters

variable {I K : Type*}

def triangle (p : Parameters I K) (a b c : I) : Triangle K where
  g01 := p.g a b
  g02 := p.g a c
  g12 := p.g b c
  g10 := p.g b a
  g20 := p.g c a
  g21 := p.g c b
  x0 := p.x a
  x1 := p.x b
  x2 := p.x c

def Diamond [LT I] [Ring K] (p : Parameters I K) : Prop :=
  ∀ a b c, a < b → b < c → (p.triangle a b c).Diamond

def ForwardNonzero [LT I] [Zero K] (p : Parameters I K) : Prop :=
  ∀ a b, a < b → p.g a b ≠ 0

theorem ForwardNonzero.triangle [Preorder I] [Zero K] {p : Parameters I K}
    (h : p.ForwardNonzero) {a b c : I} (hab : a < b) (hbc : b < c) :
    (p.triangle a b c).ForwardNonzero :=
  ⟨h a b hab, h a c (lt_trans hab hbc), h b c hbc⟩

end Parameters

/-- Coefficients for the normalized rewriting of two adjacent letters:
    `DᵢDⱼ = swap DⱼDᵢ + first Dᵢ + second Dⱼ`. -/
structure PairRule (K : Type*) where
  swap : K
  first : K
  second : K

namespace PairRule

def ofRates {K : Type*} [Field K] (forward reverse xi xj : K) : PairRule K :=
  ⟨reverse / forward, xj / forward, -xi / forward⟩

end PairRule

/-- Coefficients on the ordered support of the reduction of `D₀D₁D₂`. -/
@[ext] structure CubicNormalForm (K : Type*) where
  c210 : K
  c21 : K
  c20 : K
  c10 : K
  c0 : K
  c1 : K
  c2 : K

namespace CubicNormalForm

variable {K : Type*}

theorem eq_iff_coefficients (l r : CubicNormalForm K) :
    l = r ↔ l.c210 = r.c210 ∧ l.c21 = r.c21 ∧ l.c20 = r.c20 ∧ l.c10 = r.c10 ∧
      l.c0 = r.c0 ∧ l.c1 = r.c1 ∧ l.c2 = r.c2 := by
  cases l
  cases r
  simp only [CubicNormalForm.mk.injEq]

/-- First reduce the adjacent pair with indices 0 and 1. -/
def left [Ring K] (a b c : PairRule K) : CubicNormalForm K where
  c210 := a.swap * b.swap * c.swap
  c21 := a.swap * b.second * c.swap + a.second * c.swap
  c20 := a.swap * b.swap * c.second + a.first * b.swap
  c10 := a.swap * b.swap * c.first + a.swap * b.first
  c0 := a.first * b.first
  c1 := a.swap * b.second * c.first + a.second * c.first
  c2 := a.swap * b.second * c.second + a.first * b.second + a.second * c.second

/-- First reduce the adjacent pair with indices 1 and 2. -/
def right [Ring K] (a b c : PairRule K) : CubicNormalForm K where
  c210 := c.swap * b.swap * a.swap
  c21 := c.swap * b.swap * a.second + c.swap * b.second
  c20 := c.swap * b.swap * a.first + c.second * b.swap
  c10 := c.swap * b.first * a.swap + c.first * a.swap
  c0 := c.swap * b.first * a.first + c.first * a.first + c.second * b.first
  c1 := c.swap * b.first * a.second + c.first * a.second
  c2 := c.second * b.second

end CubicNormalForm

namespace Triangle

variable {K : Type*} [Field K]

def rule01 (t : Triangle K) : PairRule K := .ofRates t.g01 t.g10 t.x0 t.x1
def rule02 (t : Triangle K) : PairRule K := .ofRates t.g02 t.g20 t.x0 t.x2
def rule12 (t : Triangle K) : PairRule K := .ofRates t.g12 t.g21 t.x1 t.x2

def leftNormal (t : Triangle K) : CubicNormalForm K :=
  .left t.rule01 t.rule02 t.rule12

def rightNormal (t : Triangle K) : CubicNormalForm K :=
  .right t.rule01 t.rule02 t.rule12

def commonDenominator (t : Triangle K) : K := t.g01 * t.g02 * t.g12

/-- Clearing the denominators in the difference of the two reductions. -/
theorem cleared_residual (t : Triangle K) (h : t.ForwardNonzero) :
    let l := t.leftNormal
    let r := t.rightNormal
    let d := t.commonDenominator
    d * (l.c21 - r.c21) = -(t.x0 * t.g21 * (t.lambda02 - t.lambda01)) ∧
    d * (l.c20 - r.c20) = t.x1 * t.g20 * (t.lambda12 + t.lambda01) ∧
    d * (l.c10 - r.c10) = -(t.x2 * t.g10 * (t.lambda02 - t.lambda12)) ∧
    d * (l.c0 - r.c0) = t.x1 * t.x2 * (t.lambda12 + t.g01 - t.g02) ∧
    d * (l.c1 - r.c1) = -(t.x0 * t.x2 * (t.g10 - t.g21)) ∧
    d * (l.c2 - r.c2) = -(t.x0 * t.x1 * (t.lambda01 + t.g12 - t.g02)) := by
  obtain ⟨hf, hg, hh⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [leftNormal, rightNormal, CubicNormalForm.left, CubicNormalForm.right,
      rule01, rule02, rule12, PairRule.ofRates, commonDenominator,
      lambda01, lambda02, lambda12] <;>
    field_simp [hf, hg, hh] <;> ring

/-- Equality of the two cubic normal forms is equivalent to (2.5)–(2.10). -/
theorem leftNormal_eq_rightNormal_iff (t : Triangle K) (h : t.ForwardNonzero) :
    t.leftNormal = t.rightNormal ↔ t.Diamond := by
  obtain ⟨h21, h20, h10, h0, h1, h2⟩ := t.cleared_residual h
  have hd : t.commonDenominator ≠ 0 := mul_ne_zero (mul_ne_zero h.1 h.2.1) h.2.2
  have cancel (u v : K) : t.commonDenominator * (u - v) = 0 ↔ u = v := by
    simp [mul_eq_zero, hd, sub_eq_zero]
  have cubic : t.leftNormal.c210 = t.rightNormal.c210 := by
    simp only [leftNormal, rightNormal, CubicNormalForm.left, CubicNormalForm.right]
    ring
  have bridge {u v w : K} (heq : t.commonDenominator * (u - v) = w) :
      (u = v) ↔ w = 0 := by rw [← heq, cancel]
  simp only [CubicNormalForm.eq_iff_coefficients, cubic, true_and, bridge h21, bridge h20,
    bridge h10, bridge h0, bridge h1, bridge h2, neg_eq_zero, Diamond]

end Triangle
end DiffusionAlgebras
