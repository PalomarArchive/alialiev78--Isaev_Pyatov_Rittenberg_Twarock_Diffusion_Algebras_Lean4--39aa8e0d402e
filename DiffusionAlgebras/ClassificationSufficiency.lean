module

public import DiffusionAlgebras.BlendingNecessity
public import DiffusionAlgebras.ThreeGenerators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sufficiency of the rate constraints across the active and inactive sets

The number of active indices in an ordered triple is zero, one, two, or
three. The defining conditions for these cases imply the global diamond
equations.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

/-- The reciprocal and one-way alternatives for two active indices and an
inactive index. Outside the active pair, the one-way rates must also have
the displayed difference. -/
def TwoActiveRates (p : Parameters I K) (i j a : I) : Prop :=
  (p.g i a = p.g a j ∧ p.g a i = p.g j a ∧
    p.mixedDifference i a = p.g i j - p.g j i) ∨
  (p.mixedReverse a i = 0 ∧ p.mixedReverse a j = 0 ∧
    (a < i ∨ j < a → p.mixedDifference i a - p.mixedDifference j a = p.g i j - p.g j i))

/-- The two-active conditions are also necessary, including the one-way
outer positions of the inactive index. -/
theorem twoActiveRates_of_diamond (p : Parameters I K) (hf : p.ForwardNonzero) (hd : p.Diamond)
    {i j a : I} (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (ha : p.x a = 0) :
    p.TwoActiveRates i j a := by
  by_cases h : p.mixedReverse a i ≠ 0 ∨ p.mixedReverse a j ≠ 0
  · obtain ⟨h₁, h₂, h₃, _⟩ := p.twoActive_mixedRates_of_reverseNonzero hf hd hi hj hij ha h
    exact Or.inl ⟨h₁, h₂, h₃⟩
  · have hzero := not_or.mp h
    have hz₁ := not_ne_iff.mp hzero.1
    have hz₂ := not_ne_iff.mp hzero.2
    refine Or.inr ⟨hz₁, hz₂, ?_⟩
    rintro (hai | hja)
    · have haj := lt_trans hai hij
      simp only [mixedReverse, ite_eq_right (not_lt_of_gt hai)] at hz₁
      simp only [mixedReverse, ite_eq_right (not_lt_of_gt haj)] at hz₂
      have he := (hd a i j hai hij).2.2.2.1
      change p.x i * p.x j * (p.g i j - p.g j i + p.g a i - p.g a j) = 0 at he
      have hdiff := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hi hj)
      unfold mixedDifference
      linear_combination -hdiff + hz₁ - hz₂
    · have hia := lt_trans hij hja
      simp only [mixedReverse, ite_eq_left hia] at hz₁
      simp only [mixedReverse, ite_eq_left hja] at hz₂
      have he := (hd i j a hij hja).2.2.2.2.2
      change p.x i * p.x j * (p.g i j - p.g j i + p.g j a - p.g i a) = 0 at he
      have hdiff := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hi hj)
      unfold mixedDifference
      linear_combination -hdiff - hz₁ + hz₂

/-- The rate conditions for three, two, and one active indices imply all
diamond equations. With no active index every triple is homogeneous. -/
theorem diamond_of_rate_cases (p : Parameters I K) (hf : p.ForwardNonzero)
    (hA : ∀ a b c, a < b → b < c → p.x a ≠ 0 → p.x b ≠ 0 → p.x c ≠ 0 →
      (p.triangle a b c).TypeAI ∨ (p.triangle a b c).TypeAII)
    (hB : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 → ∀ a, p.x a = 0 → p.TwoActiveRates i j a)
    (hC : ∀ i, p.x i ≠ 0 → ∀ a b, a < b → p.x a = 0 → p.x b = 0 →
      p.g b a ≠ 0 → p.mixedDifference i a = p.mixedDifference i b) :
    p.Diamond := by
  intro a b c hab hbc
  have hac := lt_trans hab hbc
  have hforward := hf.triangle hab hbc
  by_cases ha : p.x a = 0 <;> by_cases hb : p.x b = 0 <;> by_cases hc : p.x c = 0
  · exact (p.triangle a b c).diamond_of_typeD ha hb hc
  · apply ((p.triangle a b c).diamond_iff_typeC_right_nonzero ha hb hc).mpr
    by_cases hz : p.g b a = 0
    · exact Or.inl hz
    · right
      have h := hC c hc a b hab ha hb hz
      unfold mixedDifference at h
      change p.g a c - p.g c a = p.g b c - p.g c b
      linear_combination -h
  · apply ((p.triangle a b c).diamond_iff_typeC_middle_nonzero ha hb hc).mpr
    by_cases hz : p.g c a = 0
    · exact Or.inl hz
    · right
      have h := hC b hb a c hac ha hc hz
      unfold mixedDifference at h
      change p.g b c - p.g c b + (p.g a b - p.g b a) = 0
      linear_combination -h
  · apply ((p.triangle a b c).diamond_iff_typeB_left_zero hforward ha hb hc).mpr
    rcases hB b c hbc hb hc a ha with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · left
      refine ⟨h₁, h₂.symm, ?_⟩
      unfold mixedDifference at h₃
      change p.g b c - p.g c b + p.g a b = p.g a c
      linear_combination h₁ - h₃
    · right
      have hi : p.g b a = 0 := by simpa only [mixedReverse, ite_eq_right (not_lt_of_gt hab)] using h₁
      have hj : p.g c a = 0 := by simpa only [mixedReverse, ite_eq_right (not_lt_of_gt hac)] using h₂
      refine ⟨hi, hj, ?_⟩
      have h := h₃ (Or.inl hab)
      unfold mixedDifference at h
      change p.g b c - p.g c b + p.g a b = p.g a c
      linear_combination -h + hi - hj
  · apply ((p.triangle a b c).diamond_iff_typeC_left_nonzero ha hb hc).mpr
    by_cases hz : p.g c b = 0
    · exact Or.inl hz
    · exact Or.inr (hC a ha b c hbc hb hc hz).symm
  · apply ((p.triangle a b c).diamond_iff_typeB_middle_zero ha hb hc).mpr
    rcases hB a c hac ha hc b hb with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, _⟩
    · exact Or.inl ⟨h₂, h₁, h₃.symm⟩
    · right
      exact ⟨by simpa only [triangle, mixedReverse, ite_eq_left hab] using h₁,
        by simpa only [triangle, mixedReverse, ite_eq_right (not_lt_of_gt hbc)] using h₂⟩
  · apply ((p.triangle a b c).diamond_iff_typeB_right_zero hforward ha hb hc).mpr
    rcases hB a b hab ha hb c hc with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · left
      refine ⟨h₂, h₁.symm, ?_⟩
      unfold mixedDifference at h₃
      change p.g a b - p.g b a + p.g b c = p.g a c
      linear_combination -h₃ - h₂
    · right
      have hi : p.g c a = 0 := by simpa only [mixedReverse, ite_eq_left hac] using h₁
      have hj : p.g c b = 0 := by simpa only [mixedReverse, ite_eq_left hbc] using h₂
      refine ⟨hi, hj, ?_⟩
      have h := h₃ (Or.inr hbc)
      unfold mixedDifference at h
      change p.g a b - p.g b a + p.g b c = p.g a c
      linear_combination -h - hi + hj
  · rcases hA a b c hab hbc ha hb hc with ⟨h02, h12, h10, h20, h21⟩ | ⟨h10, h20, h21, hAdd⟩
    · simp [Triangle.Diamond, Triangle.lambda01, Triangle.lambda02, Triangle.lambda12,
        h02, h12, h10, h20, h21]
    · simp [Triangle.Diamond, Triangle.lambda01, Triangle.lambda02, Triangle.lambda12,
        h10, h20, h21, hAdd, add_comm]

end DiffusionAlgebras.Parameters
