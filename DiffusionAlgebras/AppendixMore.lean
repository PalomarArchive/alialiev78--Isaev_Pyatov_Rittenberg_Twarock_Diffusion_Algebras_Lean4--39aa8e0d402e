module

public import DiffusionAlgebras.FourGenerators
public import DiffusionAlgebras.Presentation
public import DiffusionAlgebras.ThreeGenerators
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-generator families and quotient presentations from the appendices

Rates are oriented with respect to decreasing normal words. Equations that
kill a product in the opposite orientation are relabelled before applying
the ordered Diamond criterion.
-/

@[expose] public section

namespace DiffusionAlgebras
namespace AppendixB

/-- A table of four linear coefficients and six pairs of rates. In each pair
the forward rate comes first. The diagonal rates play no role. -/
def rateTable {K : Type*} [Zero K] (x0 x1 x2 x3 : K)
    (p01 p02 p03 p12 p13 p23 : K × K) : Parameters (Fin 4) K where
  x i := match i.val with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | _ => x3
  g i j := match i.val, j.val with
    | 0, 1 => p01.1
    | 1, 0 => p01.2
    | 0, 2 => p02.1
    | 2, 0 => p02.2
    | 0, 3 => p03.1
    | 3, 0 => p03.2
    | 1, 2 => p12.1
    | 2, 1 => p12.2
    | 1, 3 => p13.1
    | 3, 1 => p13.2
    | 2, 3 => p23.1
    | 3, 2 => p23.2
    | _, _ => 0

/-- Rates suitable for the exchange process. -/
def StochasticRates {K : Type*} [Zero K] [Preorder K] (p : Parameters (Fin 4) K) : Prop :=
  ∀ i j, i < j → 0 < p.g i j ∧ 0 ≤ p.g j i

theorem StochasticRates.forwardNonzero {K : Type*} [Zero K] [Preorder K]
    {p : Parameters (Fin 4) K} (h : StochasticRates p) : p.ForwardNonzero :=
  fun i j hij => ne_of_gt (h i j hij).1

theorem stochasticRates_iff {K : Type*} [Zero K] [Preorder K] (p : Parameters (Fin 4) K) :
    StochasticRates p ↔
      (0 < p.g 0 1 ∧ 0 ≤ p.g 1 0) ∧ (0 < p.g 0 2 ∧ 0 ≤ p.g 2 0) ∧
      (0 < p.g 0 3 ∧ 0 ≤ p.g 3 0) ∧ (0 < p.g 1 2 ∧ 0 ≤ p.g 2 1) ∧
      (0 < p.g 1 3 ∧ 0 ≤ p.g 3 1) ∧ (0 < p.g 2 3 ∧ 0 ≤ p.g 3 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
      h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 |
        exact ((by decide : ¬ _) hij).elim

section Field

variable {K : Type*} [Field K]

/-- (B.11) and (B.12), allowing an additional reverse rate. The two middle
generators exchange their roles when `firstB1` is false. -/
def case11 (firstB1 : Bool) (x0 x3 g delta h plus minus cross reverse : K) :
    Parameters (Fin 4) K :=
  if firstB1 then
    rateTable x0 0 0 x3 (h, h - delta) (plus, 0) (g, g - delta)
      (cross, reverse) (h, h - delta) (minus, 0)
  else
    rateTable x0 0 0 x3 (plus, 0) (h, h - delta) (g, g - delta)
      (cross, reverse) (minus, 0) (h, h - delta)

/-- The blending in case 11 is Diamond-compatible in either order. The
exceptional rate coincidences permit a nonzero reverse rate. -/
theorem case11_diamond_iff (firstB1 : Bool) (x0 x3 g delta h plus minus cross reverse : K)
    (hx0 : x0 ≠ 0) (hx3 : x3 ≠ 0) :
    (case11 firstB1 x0 x3 g delta h plus minus cross reverse).Diamond ↔
      reverse = 0 ∨ (plus = delta ∧ minus = delta) := by
  rw [Parameters.diamond_fin_four_iff]
  cases firstB1 <;>
    simp [case11, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12, hx0, hx3, sub_eq_zero] <;>
    aesop

/-- The B(1) and B(4) blocks of (B.15)–(B.16) in either order. Taking both
blocks of type B(4) gives (B.17)–(B.18). -/
def leftBlend (leftB1 rightB1 : Bool) (x2 x3 g delta h f cross reverse : K) :
    Parameters (Fin 4) K :=
  rateTable 0 0 x2 x3 (cross, reverse)
    (h - delta, if leftB1 then h else 0) (h, if leftB1 then h - delta else 0)
    (f - delta, if rightB1 then f else 0) (f, if rightB1 then f - delta else 0)
    (g, g - delta)

/-- The blend needs only the oriented zero-product relation. This applies
to both orderings of the generators in (B.16). -/
theorem leftBlend_diamond (leftB1 rightB1 : Bool) (x2 x3 g delta h f cross : K) :
    (leftBlend leftB1 rightB1 x2 x3 g delta h f cross 0).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  cases leftB1 <;> cases rightB1 <;>
    simp [leftBlend, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12]

/-- (B.19)–(B.20), with an extra reverse rate for the inactive pair. -/
def case15 (x1 x2 g delta h f cross reverse : K) : Parameters (Fin 4) K :=
  rateTable 0 x1 x2 0 (f - delta, 0) (f, 0) (cross, reverse)
    (g, g - delta) (h, 0) (h - delta, 0)

/-- The extra reverse rate in case 15 is possible only when the two mixed
rates sum to the core difference. Strictly positive forward rates exclude
this equality. -/
theorem case15_diamond_iff (x1 x2 g delta h f cross reverse : K) (hx1 : x1 ≠ 0) :
    (case15 x1 x2 g delta h f cross reverse).Diamond ↔ reverse = 0 ∨ h + f = delta := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case15, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12, hx1]
  ring_nf
  simp only [sub_eq_zero]
  aesop

/-- (B.21)–(B.22), with an extra reverse rate for the inactive pair. -/
def case16 (x1 x3 g delta plus minus h cross reverse : K) : Parameters (Fin 4) K :=
  rateTable 0 x1 0 x3 (h - delta, 0) (cross, reverse) (h, 0)
    (plus, 0) (g, g - delta) (minus, 0)

/-- The general Diamond criterion for this particular rate table. -/
theorem case16_diamond_iff (x1 x3 g delta plus minus h cross reverse : K)
    (hx1 : x1 ≠ 0) (hx3 : x3 ≠ 0) :
    (case16 x1 x3 g delta plus minus h cross reverse).Diamond ↔
      reverse = 0 ∨ (plus + h = delta ∧ h = minus) := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case16, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12, hx1, hx3, sub_eq_zero]
  ring_nf
  simp only [sub_eq_zero]
  aesop

/-- The general table with a single nonzero coefficient at generator 0.
Equal offsets allow arbitrary passive exchange rates. -/
def cFirst (x0 f1 f2 f3 d1 d2 d3 : K)
    (p12 p13 p23 : K × K) : Parameters (Fin 4) K :=
  rateTable x0 0 0 0 (f1, f1 - d1) (f2, f2 - d2) (f3, f3 - d3) p12 p13 p23

/-- The complete criterion for (B.9), (B.23)–(B.24), and (B.25)–(B.26).
Each nonzero reverse rate enforces equality of the corresponding offsets. -/
theorem cFirst_diamond_iff (x0 f1 f2 f3 d1 d2 d3 : K) (p12 p13 p23 : K × K) (hx0 : x0 ≠ 0) :
    (cFirst x0 f1 f2 f3 d1 d2 d3 p12 p13 p23).Diamond ↔
      (p12.2 = 0 ∨ d1 = d2) ∧ (p13.2 = 0 ∨ d1 = d3) ∧ (p23.2 = 0 ∨ d2 = d3) := by
  rw [Parameters.diamond_fin_four_iff]
  simp [cFirst, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12, hx0, sub_eq_zero]
  aesop

/-- (B.1), the pure type A-I four-generator family. -/
def case1 (x0 x1 x2 x3 g : K) : Parameters (Fin 4) K :=
  rateTable x0 x1 x2 x3 (g, g) (g, g) (g, g) (g, g) (g, g) (g, g)

theorem case1_diamond (x0 x1 x2 x3 g : K) : (case1 x0 x1 x2 x3 g).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case1, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12]

/-- Arrange one passive and three active labels for the A extensions. In the
interleaved order the originally first active generator precedes the passive
one, as required when (B.3) or (B.5) contains the product D₁D₀. -/
def singlePassive (interleaved : Bool) (x1 x2 x3 : K)
    (a12 a13 a23 mixed1 mixed2 mixed3 : K × K) : Parameters (Fin 4) K :=
  if interleaved then
    rateTable x1 0 x2 x3 mixed1 a12 a13 mixed2 mixed3 a23
  else
    rateTable 0 x1 x2 x3 mixed1 mixed2 mixed3 a12 a13 a23

/-- (B.2), with the two-way commutator rates to the passive generator. -/
def case2 (x1 x2 x3 g h : K) : Parameters (Fin 4) K :=
  singlePassive false x1 x2 x3 (g, g) (g, g) (g, g) (h, h) (h, h) (h, h)

theorem case2_diamond (x1 x2 x3 g h : K) : (case2 x1 x2 x3 g h).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case2, singlePassive, rateTable, Parameters.triangle, Triangle.Diamond,
    Triangle.lambda01, Triangle.lambda02, Triangle.lambda12]

/-- (B.3), with the passive generator outside or interleaved. In the outside
case the parameter `minus` is the printed g₀. -/
def case3 (interleaved : Bool) (x1 x2 x3 g plus minus : K) : Parameters (Fin 4) K :=
  singlePassive interleaved x1 x2 x3 (g, g) (g, g) (g, g)
    (if interleaved then plus else minus, 0) (minus, 0) (minus, 0)

theorem case3_diamond (interleaved : Bool) (x1 x2 x3 g plus minus : K) :
    (case3 interleaved x1 x2 x3 g plus minus).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  cases interleaved <;>
    simp [case3, singlePassive, rateTable, Parameters.triangle, Triangle.Diamond,
      Triangle.lambda01, Triangle.lambda02, Triangle.lambda12]

/-- (B.4), with forward rates the differences of the four potentials. -/
def case4 (x0 x1 x2 x3 v0 v1 v2 v3 : K) : Parameters (Fin 4) K :=
  rateTable x0 x1 x2 x3 (v0 - v1, 0) (v0 - v2, 0) (v0 - v3, 0)
    (v1 - v2, 0) (v1 - v3, 0) (v2 - v3, 0)

theorem case4_diamond (x0 x1 x2 x3 v0 v1 v2 v3 : K) :
    (case4 x0 x1 x2 x3 v0 v1 v2 v3).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case4, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12]

/-- (B.5), with the same passive positions as (B.3). In the outside case the
parameter `minus` is the passive potential g₀. -/
def case5 (interleaved : Bool) (x1 x2 x3 v1 v2 v3 plus minus : K) :
    Parameters (Fin 4) K :=
  singlePassive interleaved x1 x2 x3 (v1 - v2, 0) (v1 - v3, 0) (v2 - v3, 0)
    (if interleaved then plus else minus - v1, 0) (minus - v2, 0) (minus - v3, 0)

theorem case5_diamond (interleaved : Bool) (x1 x2 x3 v1 v2 v3 plus minus : K) :
    (case5 interleaved x1 x2 x3 v1 v2 v3 plus minus).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  cases interleaved <;>
    simp [case5, singlePassive, rateTable, Parameters.triangle, Triangle.Diamond,
      Triangle.lambda01, Triangle.lambda02, Triangle.lambda12]

/-- (B.6), where the passive generators between the active ones are both
attached by type B(1) rates. -/
def case6 (x0 x3 g delta h f : K) (middle : K × K) : Parameters (Fin 4) K :=
  rateTable x0 0 0 x3 (h, h - delta) (f, f - delta) (g, g - delta)
    middle (h, h - delta) (f, f - delta)

theorem case6_diamond (x0 x3 g delta h f : K) (middle : K × K) :
    (case6 x0 x3 g delta h f middle).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [case6, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12]

/-- (B.7), with identical left and right mixed rates for the two passive
generators. -/
theorem case7_diamond (x0 x3 g delta plus minus cross reverse : K) (hx0 : x0 ≠ 0)
    (hx3 : x3 ≠ 0) : (bTwoMiddle x0 x3 g delta plus plus cross minus minus reverse).Diamond :=
  (bTwoMiddle_diamond_iff x0 x3 g delta plus plus cross minus minus reverse hx0 hx3).2
    (Or.inr ⟨rfl, rfl⟩)

/-- (B.8), with both passive generators before the active pair. -/
theorem case8_diamond (x2 x3 g delta h cross reverse : K) :
    (leftBlend false false x2 x3 g delta h h cross reverse).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [leftBlend, rateTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
    Triangle.lambda02, Triangle.lambda12]

/-- (B.9), with a common offset at the sole active generator. -/
theorem case9_diamond (x0 f1 f2 f3 delta : K) (p12 p13 p23 : K × K) (hx0 : x0 ≠ 0) :
    (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).Diamond :=
  (cFirst_diamond_iff x0 f1 f2 f3 delta delta delta p12 p13 p23 hx0).2
    ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

/-- (B.10), the homogeneous four-generator family. -/
theorem case10_diamond (p01 p02 p03 p12 p13 p23 : K × K) :
    (rateTable 0 0 0 0 p01 p02 p03 p12 p13 p23).Diamond := by
  rw [Parameters.diamond_fin_four_iff]
  simp [rateTable, Parameters.triangle, Triangle.Diamond]

/-- (B.11)–(B.12), including the interchange of the two passive generators. -/
theorem case11_diamond (firstB1 : Bool) (x0 x3 g delta h plus minus cross : K)
    (hx0 : x0 ≠ 0) (hx3 : x3 ≠ 0) :
    (case11 firstB1 x0 x3 g delta h plus minus cross 0).Diamond :=
  (case11_diamond_iff firstB1 x0 x3 g delta h plus minus cross 0 hx0 hx3).2 (Or.inl rfl)

/-- (B.15)–(B.16), including the alternative order of the passive pair. -/
theorem case13_diamond (leftB1 : Bool) (x2 x3 g delta h f cross : K) :
    (leftBlend leftB1 (!leftB1) x2 x3 g delta h f cross 0).Diamond :=
  leftBlend_diamond leftB1 (!leftB1) x2 x3 g delta h f cross

/-- (B.17)–(B.18). -/
theorem case14_diamond (x2 x3 g delta h f cross : K) :
    (leftBlend false false x2 x3 g delta h f cross 0).Diamond :=
  leftBlend_diamond false false x2 x3 g delta h f cross

/-- (B.19)–(B.20). -/
theorem case15_diamond (x1 x2 g delta h f cross : K) (hx1 : x1 ≠ 0) :
    (case15 x1 x2 g delta h f cross 0).Diamond :=
  (case15_diamond_iff x1 x2 g delta h f cross 0 hx1).2 (Or.inl rfl)

/-- (B.21)–(B.22). -/
theorem case16_diamond (x1 x3 g delta plus minus h cross : K) (hx1 : x1 ≠ 0) (hx3 : x3 ≠ 0) :
    (case16 x1 x3 g delta plus minus h cross 0).Diamond :=
  (case16_diamond_iff x1 x3 g delta plus minus h cross 0 hx1 hx3).2 (Or.inl rfl)

/-- (B.23)–(B.24). The two passive generators of the first block have the
same offset. The interleaved variant uses the printed labels in the order
0, 1, 3, 2, making D₃D₂ a forward product. -/
def case17 (interleaved : Bool) (x0 f1 f2 f3 delta e cross1 cross2 : K)
    (sameBlock : K × K) : Parameters (Fin 4) K :=
  if interleaved then
    cFirst x0 f1 f3 f2 delta e delta (cross1, 0) sameBlock (cross2, 0)
  else
    cFirst x0 f1 f2 f3 delta delta e sameBlock (cross1, 0) (cross2, 0)

theorem case17_diamond (interleaved : Bool) (x0 f1 f2 f3 delta e cross1 cross2 : K)
    (sameBlock : K × K) (hx0 : x0 ≠ 0) :
    (case17 interleaved x0 f1 f2 f3 delta e cross1 cross2 sameBlock).Diamond := by
  cases interleaved
  · exact (cFirst_diamond_iff x0 f1 f2 f3 delta delta e sameBlock (cross1, 0) (cross2, 0) hx0).2
      ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
  · exact (cFirst_diamond_iff x0 f1 f3 f2 delta e delta (cross1, 0) sameBlock (cross2, 0) hx0).2
      ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩

/-- (B.25)–(B.26), with an independent offset for each passive generator. -/
theorem case18_diamond (x0 f1 f2 f3 d1 d2 d3 q12 q13 q23 : K) (hx0 : x0 ≠ 0) :
    (cFirst x0 f1 f2 f3 d1 d2 d3 (q12, 0) (q13, 0) (q23, 0)).Diamond :=
  (cFirst_diamond_iff x0 f1 f2 f3 d1 d2 d3 (q12, 0) (q13, 0) (q23, 0) hx0).2
    ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

end Field

/-- Reflection reverses the products and then reverses the names of the
generators so that the forward rates remain forward. The linear coefficients
change sign with the orientation. -/
def reflect {n : Nat} {K : Type*} [Neg K] (p : Parameters (Fin n) K) : Parameters (Fin n) K where
  g a b := p.g b.rev a.rev
  x a := -p.x a.rev

theorem reflect_reflect {n : Nat} {K : Type*} [Ring K] (p : Parameters (Fin n) K) :
    reflect (reflect p) = p := by
  cases p
  simp [reflect]

theorem reflect_diamond {n : Nat} {K : Type*} [CommRing K] {p : Parameters (Fin n) K}
    (h : p.Diamond) : (reflect p).Diamond := by
  intro a b c hab hbc
  have hc := h c.rev b.rev a.rev (Fin.rev_lt_rev.mpr hbc) (Fin.rev_lt_rev.mpr hab)
  simp only [Parameters.triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
    Triangle.lambda12, reflect] at hc ⊢
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h₃
  · linear_combination -h₂
  · linear_combination -h₁
  · linear_combination h₆
  · linear_combination -h₅
  · linear_combination h₄

theorem reflect_diamond_iff {n : Nat} {K : Type*} [CommRing K] (p : Parameters (Fin n) K) :
    (reflect p).Diamond ↔ p.Diamond := by
  constructor
  · intro h
    simpa only [reflect_reflect] using reflect_diamond h
  · exact reflect_diamond

theorem reflect_stochasticRates {K : Type*} [Zero K] [Neg K] [Preorder K]
    {p : Parameters (Fin 4) K} (h : StochasticRates p) : StochasticRates (reflect p) := by
  intro i j hij
  exact h j.rev i.rev (Fin.rev_lt_rev.mpr hij)

section PositiveExamples

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem case15_reverse_eq_zero_of_stochastic (x1 x2 g delta h f cross reverse : K) (hx1 : x1 ≠ 0)
    (hp : StochasticRates (case15 x1 x2 g delta h f cross reverse))
    (hd : (case15 x1 x2 g delta h f cross reverse).Diamond) : reverse = 0 := by
  have hf : 0 < f - delta := (hp 0 1 (by decide)).1
  have hh : 0 < h := (hp 1 3 (by decide)).1
  have hlt : delta < h + f := (sub_pos.mp hf).trans_le (le_add_of_nonneg_left hh.le)
  exact ((case15_diamond_iff x1 x2 g delta h f cross reverse hx1).mp hd).resolve_right hlt.ne.symm

theorem case16_reverse_eq_zero_of_stochastic (x1 x3 g delta plus minus h cross reverse : K)
    (hx1 : x1 ≠ 0) (hx3 : x3 ≠ 0)
    (hp : StochasticRates (case16 x1 x3 g delta plus minus h cross reverse))
    (hd : (case16 x1 x3 g delta plus minus h cross reverse).Diamond) : reverse = 0 := by
  have hh : 0 < h - delta := (hp 0 1 (by decide)).1
  have hplus : 0 < plus := (hp 1 2 (by decide)).1
  have hlt : delta < plus + h := (sub_pos.mp hh).trans_le (le_add_of_nonneg_left hplus.le)
  exact ((case16_diamond_iff x1 x3 g delta plus minus h cross reverse hx1 hx3).mp hd).resolve_right
    (fun e => hlt.ne (e.1.symm))

/-- Explicit integer-valued rates witnessing nonempty admissible parameter
ranges for every numbered family. The index is zero-based. The optional
variant selects the displayed order in cases with two labelled branches. -/
def caseRepresentative (variant : Bool) (caseIndex : Fin 18) : Parameters (Fin 4) K :=
  match caseIndex.val with
  | 0 => case1 1 1 1 1 1
  | 1 => case2 1 1 1 1 1
  | 2 => case3 variant 1 1 1 1 1 1
  | 3 => case4 1 1 1 1 4 3 2 1
  | 4 => case5 variant 1 1 1 3 2 1 2 4
  | 5 => case6 1 1 3 1 2 4 (1, 1)
  | 6 => bTwoMiddle 1 1 3 1 2 2 1 3 3 1
  | 7 => leftBlend false false 1 1 3 1 2 2 1 1
  | 8 => cFirst 1 2 2 2 1 1 1 (1, 1) (1, 1) (1, 1)
  | 9 => rateTable 0 0 0 0 (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1)
  | 10 => case11 variant 1 1 3 1 2 2 2 1 0
  | 11 => bTwoMiddle 1 1 3 1 2 3 1 2 3 0
  | 12 => leftBlend variant (!variant) 1 1 3 1 2 4 1 0
  | 13 => leftBlend false false 1 1 3 1 2 4 1 0
  | 14 => case15 1 1 3 1 2 4 1 0
  | 15 => case16 1 1 3 1 2 3 2 1 0
  | 16 => case17 variant 1 2 4 7 1 3 1 1 (1, 1)
  | _ => cFirst 1 2 3 4 1 2 3 (1, 0) (1, 0) (1, 0)

set_option maxHeartbeats 1000000 in
/-- Every displayed family and order admits strictly positive forward rates
and nonnegative reverse rates. These witnesses satisfy the Diamond equations. -/
theorem representative_admissible (variant : Bool) (caseIndex : Fin 18) :
    let p : Parameters (Fin 4) K := caseRepresentative variant caseIndex
    StochasticRates p ∧ p.Diamond := by
  change StochasticRates (caseRepresentative variant caseIndex : Parameters (Fin 4) K) ∧ _
  constructor
  · rw [stochasticRates_iff]
    fin_cases caseIndex <;>
      norm_num [caseRepresentative, case1, case2, case3, case4, case5, case6,
        case11, case15, case16, case17, leftBlend, cFirst, bTwoMiddle, rateTable, singlePassive] <;>
      cases variant <;>
      norm_num [rateTable, singlePassive, cFirst, bTwoMiddle]
  · fin_cases caseIndex
    · exact case1_diamond 1 1 1 1 1
    · exact case2_diamond 1 1 1 1 1
    · exact case3_diamond variant 1 1 1 1 1 1
    · exact case4_diamond 1 1 1 1 4 3 2 1
    · exact case5_diamond variant 1 1 1 3 2 1 2 4
    · exact case6_diamond 1 1 3 1 2 4 (1, 1)
    · exact case7_diamond 1 1 3 1 2 3 1 1 one_ne_zero one_ne_zero
    · exact case8_diamond 1 1 3 1 2 1 1
    · exact case9_diamond 1 2 2 2 1 (1, 1) (1, 1) (1, 1) one_ne_zero
    · exact case10_diamond (1, 1) (1, 1) (1, 1) (1, 1) (1, 1) (1, 1)
    · exact case11_diamond variant 1 1 3 1 2 2 2 1 one_ne_zero one_ne_zero
    · exact bTwoMiddle_B14 1 1 3 1 2 3 1 2 3 one_ne_zero one_ne_zero
    · exact case13_diamond variant 1 1 3 1 2 4 1
    · exact case14_diamond 1 1 3 1 2 4 1
    · exact case15_diamond 1 1 3 1 2 4 1 one_ne_zero
    · exact case16_diamond 1 1 3 1 2 3 2 1 one_ne_zero one_ne_zero
    · exact case17_diamond variant 1 2 4 7 1 3 1 1 (1, 1) one_ne_zero
    · exact case18_diamond 1 2 3 4 1 2 3 1 1 1 one_ne_zero

end PositiveExamples

end AppendixB
end DiffusionAlgebras

namespace DiffusionAlgebras.AppendixA

open Parameters

variable {K : Type*} [CommRing K]

/-- The substitution (A.9): subtract the reverse rate from the forward
rate of the commuting pair and set the reverse rate to zero. -/
def absorbReverse12 (p : Parameters (Fin 3) K) : Parameters (Fin 3) K where
  x := p.x
  g i j := match i.val, j.val with
    | 1, 2 => p.g 1 2 - p.g 2 1
    | 2, 1 => 0
    | _, _ => p.g i j

/-- The equations define the same representations in every coefficient
algebra where the generators at 1 and 2 commute. -/
theorem satisfiesRelations_absorbReverse12_iff {A : Type*} [Ring A] [Algebra K A]
    (p : Parameters (Fin 3) K) (D : Fin 3 → A) (h : Commute (D 1) (D 2)) :
    (absorbReverse12 p).SatisfiesRelations D ↔ p.SatisfiesRelations D := by
  have eqLeft (i j : Fin 3) (hij : i < j) :
      (absorbReverse12 p).relationLeft D i j = p.relationLeft D i j := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact ((by decide : ¬ _) hij).elim
      | rfl
      | simp [absorbReverse12, Parameters.relationLeft, sub_smul, h.eq]
  constructor <;> intro hd i j hij
  · rw [← eqLeft i j hij]
    exact hd hij
  · rw [eqLeft i j hij]
    exact hd hij

/-- The defining relations together with the commutation imposed in (A.8). -/
def withCommuting12 (p : Parameters (Fin 3) K) : RingCon (FreeAlgebra K (Fin 3)) :=
  ringConGen (fun a b => p.DefiningRelation a b ∨
    (a = FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2 ∧ b = FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1))

private theorem withCommuting12_le_iff (p : Parameters (Fin 3) K)
    (c : RingCon (FreeAlgebra K (Fin 3))) :
    withCommuting12 p ≤ c ↔
      p.SatisfiesRelations ((c.mkₐ K) ∘ FreeAlgebra.ι K) ∧
      Commute (c.mkₐ K (FreeAlgebra.ι K 1)) (c.mkₐ K (FreeAlgebra.ι K 2)) := by
  rw [withCommuting12, RingCon.ringConGen_le]
  constructor
  · intro h
    constructor
    · intro i j hij
      have eq := Quotient.sound (h _ _ (Or.inl (Parameters.DefiningRelation.pair (p := p) i j hij)))
      change c.mkₐ K (p.relationLeft (FreeAlgebra.ι K) i j) =
        c.mkₐ K (p.relationRight (FreeAlgebra.ι K) i j) at eq
      simpa [Parameters.relationLeft, Parameters.relationRight, Function.comp_apply] using eq
    · have eq := Quotient.sound (h _ _ (Or.inr ⟨rfl, rfl⟩) :
        c (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2) (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1))
      change c.mkₐ K (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2) =
        c.mkₐ K (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1) at eq
      exact show c.mkₐ K (FreeAlgebra.ι K 1) * c.mkₐ K (FreeAlgebra.ι K 2) =
        c.mkₐ K (FreeAlgebra.ι K 2) * c.mkₐ K (FreeAlgebra.ι K 1) by
        simpa only [map_mul] using eq
  · rintro ⟨h, hcomm⟩ _ _ (hdef | ⟨rfl, rfl⟩)
    · rcases hdef with ⟨i, j, hij⟩
      apply Quotient.exact
      change c.mkₐ K (p.relationLeft (FreeAlgebra.ι K) i j) =
        c.mkₐ K (p.relationRight (FreeAlgebra.ι K) i j)
      simpa [Parameters.relationLeft, Parameters.relationRight, Function.comp_apply] using h hij
    · apply Quotient.exact
      change c.mkₐ K (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 2) =
        c.mkₐ K (FreeAlgebra.ι K 2 * FreeAlgebra.ι K 1)
      simpa only [map_mul] using hcomm.eq

/-- The two presentations in (A.8) and (A.9) give the identical quotient
of the free algebra when the commutation relation is imposed. -/
theorem withCommuting12_absorbReverse12 (p : Parameters (Fin 3) K) :
    withCommuting12 (absorbReverse12 p) = withCommuting12 p := by
  apply le_antisymm
  · have ⟨h, hcomm⟩ := (withCommuting12_le_iff p (withCommuting12 p)).mp le_rfl
    exact (withCommuting12_le_iff _ _).mpr
      ⟨(satisfiesRelations_absorbReverse12_iff p _ hcomm).mpr h, hcomm⟩
  · have ⟨h, hcomm⟩ := (withCommuting12_le_iff (absorbReverse12 p)
        (withCommuting12 (absorbReverse12 p))).mp le_rfl
    exact (withCommuting12_le_iff _ _).mpr
      ⟨(satisfiesRelations_absorbReverse12_iff p _ hcomm).mp h, hcomm⟩

/-- Imposing the extra commutator relation is a quotient of the original
diffusion algebra. -/
def imposeCommuting12 (p : Parameters (Fin 3) K) :
    p.Presented →ₐ[K] (withCommuting12 p).Quotient :=
  RingCon.factorₐ K <| by
    rw [Parameters.congruence, RingCon.ringConGen_le]
    intro a b h
    exact RingConGen.Rel.of a b (Or.inl h)

/-- Every element in the augmented presentation comes from the original one. -/
theorem imposeCommuting12_surjective (p : Parameters (Fin 3) K) :
    Function.Surjective (imposeCommuting12 p) := by
  intro y
  obtain ⟨b, rfl⟩ := (withCommuting12 p).mkₐ_surjective (α := K) y
  exact ⟨p.quotientHom b, rfl⟩

/-- With nonzero forward rates in the original table, nonvanishing of the
difference at the modified pair suffices for (2.3) after substitution. -/
theorem absorbReverse12_forwardNonzero (p : Parameters (Fin 3) K)
    (hg : p.ForwardNonzero) (h12 : p.g 1 2 ≠ p.g 2 1) :
    (absorbReverse12 p).ForwardNonzero := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact ((by decide : ¬ _) hij).elim |
      exact hg 0 1 (by decide) | exact hg 0 2 (by decide) | exact sub_ne_zero.mpr h12

/-- Under (A.2) and the two zero reverse rates of (A.8), absorbing the
remaining reverse rate gives the algebraic rate table of type AII. -/
theorem absorbReverse12_typeAII {F : Type*} [Field F] (p : Parameters (Fin 3) F)
    (h10 : p.g 1 0 = 0) (h20 : p.g 2 0 = 0)
    (hcycle : p.g 0 1 - p.g 1 0 + p.g 1 2 - p.g 2 1 + p.g 2 0 - p.g 0 2 = 0) :
    ((absorbReverse12 p).triangle 0 1 2).TypeAII := by
  refine ⟨h10, h20, rfl, ?_⟩
  change p.g 0 2 = p.g 0 1 + (p.g 1 2 - p.g 2 1)
  linear_combination -hcycle - h10 + h20

end DiffusionAlgebras.AppendixA

namespace DiffusionAlgebras.AppendixB

variable {K : Type*} [Field K]

section Translation

variable {A : Type*} [Ring A] [Algebra K A]

/-- Shift generator 0 by a scalar. -/
def shiftGeneratorZero (c : K) (D : Fin 4 → A) (i : Fin 4) : A :=
  if i = 0 then D i - c • (1 : A) else D i

private theorem shift_mixed_eq (d0 da : A) (g delta c x : K) :
    (g • ((d0 - c • (1 : A)) * da) - (g - delta) • (da * (d0 - c • 1)) =
      0 - (x + delta * c) • da) ↔
    (g • (d0 * da) - (g - delta) • (da * d0) = 0 - x • da) := by
  have h :
      g • ((d0 - c • (1 : A)) * da) - (g - delta) • (da * (d0 - c • 1)) =
        (g • (d0 * da) - (g - delta) • (da * d0)) - (delta * c) • da := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [h, add_smul, sub_add_eq_sub_sub, sub_left_inj]

/-- The shift in Appendix B, case 9, changes only the coefficient of the
sole active generator, by the common offset times the shift. -/
theorem cFirst_shift_satisfiesRelations_iff (x0 f1 f2 f3 delta c : K)
    (p12 p13 p23 : K × K) (D : Fin 4 → A) :
    (cFirst (x0 + delta * c) f1 f2 f3 delta delta delta p12 p13 p23).SatisfiesRelations
        (shiftGeneratorZero c D) ↔
    (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).SatisfiesRelations D := by
  have bridge (i j : Fin 4) (hij : i < j) :
      (cFirst (x0 + delta * c) f1 f2 f3 delta delta delta p12 p13 p23).relationLeft
          (shiftGeneratorZero c D) i j =
        (cFirst (x0 + delta * c) f1 f2 f3 delta delta delta p12 p13 p23).relationRight
          (shiftGeneratorZero c D) i j ↔
      (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).relationLeft D i j =
        (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).relationRight D i j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ((by decide : ¬ _) hij).elim | exact Iff.rfl |
        (simpa [shiftGeneratorZero, cFirst, rateTable, Parameters.relationLeft,
          Parameters.relationRight] using shift_mixed_eq (D 0) (D _) _ delta c x0)
  constructor <;> intro h i j hij
  · exact (bridge i j hij).mp (h hij)
  · exact (bridge i j hij).mpr (h hij)

end Translation

/-- Translating generator 0 gives an isomorphism of the exact
quadratic-linear presentations. -/
def cFirst_shift_equiv (x0 f1 f2 f3 delta c : K) (p12 p13 p23 : K × K) :
    (cFirst (x0 + delta * c) f1 f2 f3 delta delta delta p12 p13 p23).Presented ≃ₐ[K]
    (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).Presented := by
  let p := cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23
  let q := cFirst (x0 + delta * c) f1 f2 f3 delta delta delta p12 p13 p23
  have hfor : q.SatisfiesRelations (shiftGeneratorZero c p.generator) :=
    (cFirst_shift_satisfiesRelations_iff x0 f1 f2 f3 delta c p12 p13 p23 p.generator).2
      p.satisfiesRelations_generator
  have hback : p.SatisfiesRelations (shiftGeneratorZero (-c) q.generator) := by
    have h := (cFirst_shift_satisfiesRelations_iff (x0 + delta * c) f1 f2 f3 delta (-c)
      p12 p13 p23 q.generator).2 q.satisfiesRelations_generator
    rwa [show x0 + delta * c + delta * (-c) = x0 by ring] at h
  let forward := q.lift _ hfor
  let inverse := p.lift _ hback
  refine AlgEquiv.ofAlgHom forward inverse ?_ ?_
  · apply p.hom_ext
    intro i
    change forward (inverse (p.generator i)) = p.generator i
    by_cases hi : i = 0
    · simp only [forward, inverse, Parameters.lift_generator, shiftGeneratorZero, hi, ite_true,
        map_sub, map_smul, map_one]
      module
    · simp only [forward, inverse, Parameters.lift_generator, shiftGeneratorZero, hi, ite_false]
  · apply q.hom_ext
    intro i
    change inverse (forward (q.generator i)) = q.generator i
    by_cases hi : i = 0
    · simp only [forward, inverse, Parameters.lift_generator, shiftGeneratorZero, hi, ite_true,
        map_sub, map_smul, map_one]
      module
    · simp only [forward, inverse, Parameters.lift_generator, shiftGeneratorZero, hi, ite_false]

/-- (B.9) has the homogeneous presentation (B.10) after substituting
D₀ − x₀/Λ for D₀ when the common offset Λ is nonzero. -/
noncomputable def case9_homogeneous_equiv (x0 f1 f2 f3 delta : K) (p12 p13 p23 : K × K)
    (hdelta : delta ≠ 0) :
    (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23).Presented ≃ₐ[K]
    (cFirst 0 f1 f2 f3 delta delta delta p12 p13 p23).Presented := by
  have h := cFirst_shift_equiv (0 : K) f1 f2 f3 delta (x0 / delta) p12 p13 p23
  rw [show (0 : K) + delta * (x0 / delta) = x0 by field_simp; ring] at h
  exact h

end DiffusionAlgebras.AppendixB
