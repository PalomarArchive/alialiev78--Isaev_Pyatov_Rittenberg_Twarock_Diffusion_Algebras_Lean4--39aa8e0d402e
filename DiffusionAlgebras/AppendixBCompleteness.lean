module

public import DiffusionAlgebras.AppendixMore
public import DiffusionAlgebras.ConstructionClassification
public import DiffusionAlgebras.FamiliesCD
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The scope of the four-generator list in Appendix B

We compare rate tables away from the diagonal, since no relation involves
two equal indices. The file classifies the zero-source, one-source,
three-source, all-active, and endpoint-active slices, using reflection
for the complementary three-source orders. An interior single source
in a strictly oriented rate table gives an omission from the displayed
list, including specializations that erase some sources.
-/

@[expose] public section

namespace DiffusionAlgebras.AppendixB

variable {K : Type*}

/-- Equality of the coefficients that occur in the defining equations. -/
def SamePresentation (p q : Parameters (Fin 4) K) : Prop :=
  (∀ i, p.x i = q.x i) ∧ ∀ i j, i ≠ j → p.g i j = q.g i j

theorem SamePresentation.diamond_iff [Ring K] {p q : Parameters (Fin 4) K}
    (h : SamePresentation p q) : p.Diamond ↔ q.Diamond := by
  have htriangle (a b c : Fin 4) (hab : a < b) (hbc : b < c) :
      p.triangle a b c = q.triangle a b c := by
    have hac := hab.trans hbc
    simp [Parameters.triangle, h.1, h.2 _ _ hab.ne, h.2 _ _ hab.ne.symm,
      h.2 _ _ hac.ne, h.2 _ _ hac.ne.symm, h.2 _ _ hbc.ne, h.2 _ _ hbc.ne.symm]
  constructor
  · intro hd a b c hab hbc
    rw [← htriangle a b c hab hbc]
    exact hd a b c hab hbc
  · intro hd a b c hab hbc
    rw [htriangle a b c hab hbc]
    exact hd a b c hab hbc

theorem SamePresentation.stochasticRates_iff [Zero K] [Preorder K] {p q : Parameters (Fin 4) K}
    (h : SamePresentation p q) : StochasticRates p ↔ StochasticRates q := by
  constructor
  · intro hS a b hab
    rw [← h.2 a b hab.ne, ← h.2 b a hab.ne.symm]
    exact hS a b hab
  · intro hS a b hab
    rw [h.2 a b hab.ne, h.2 b a hab.ne.symm]
    exact hS a b hab

/-- The only possible zero-source presentation is (B.10). -/
theorem no_source_same_case10 [Zero K] (p : Parameters (Fin 4) K) (hx : ∀ i, p.x i = 0) :
    SamePresentation p (rateTable 0 0 0 0 (p.g 0 1, p.g 1 0) (p.g 0 2, p.g 2 0)
      (p.g 0 3, p.g 3 0) (p.g 1 2, p.g 2 1) (p.g 1 3, p.g 3 1) (p.g 2 3, p.g 3 2)) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> exact hx _
  · intro i j hne
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hne rfl).elim

section OrderedField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CharZero K]

/-- With four nonzero sources and positive forward rates, the two possibilities
are exactly (B.1) and (B.4) with strictly decreasing potentials. -/
theorem all_active_same_case1_or_case4 (p : Parameters (Fin 4) K) (hS : StochasticRates p)
    (hx : ∀ i, p.x i ≠ 0) :
    p.Diamond ↔
      (∃ g > 0, SamePresentation p (case1 (p.x 0) (p.x 1) (p.x 2) (p.x 3) g)) ∨
      (∃ v0 v1 v2 v3 : K, v1 < v0 ∧ v2 < v1 ∧ v3 < v2 ∧
        SamePresentation p (case4 (p.x 0) (p.x 1) (p.x 2) (p.x 3) v0 v1 v2 v3)) := by
  constructor
  · intro hd
    obtain ⟨g, _, hg⟩ | ⟨u, _, hu⟩ :=
      (p.diamond_iff_pureA (o := 0) (a := 1) (b := 2) (fun i => Fin.zero_le i)
        (by decide) (by decide) hS.forwardNonzero hx).mp hd
    · left
      have hp : 0 < g := (hg 0 1 (by decide)).1 ▸ (hS 0 1 (by decide)).1
      refine ⟨g, hp, ?_, ?_⟩
      · intro i
        fin_cases i <;> rfl
      · intro i j hne
        fin_cases i <;> fin_cases j <;>
          first | exact (hne rfl).elim | exact (hg _ _ (by decide)).1 |
            exact (hg _ _ (by decide)).2
    · right
      have hp (i j : Fin 4) (hij : i < j) : u j < u i :=
        sub_pos.mp ((hu i j hij).1 ▸ (hS i j hij).1)
      refine ⟨u 0, u 1, u 2, u 3, hp 0 1 (by decide), hp 1 2 (by decide), hp 2 3 (by decide),
        ?_, ?_⟩
      · intro i
        fin_cases i <;> rfl
      · intro i j hne
        fin_cases i <;> fin_cases j <;>
          first | exact (hne rfl).elim | exact (hu _ _ (by decide)).1 |
            exact (hu _ _ (by decide)).2
  · rintro (⟨g, _, h⟩ | ⟨v0, v1, v2, v3, _, _, _, h⟩)
    · exact h.diamond_iff.mpr (case1_diamond _ _ _ _ _)
    · exact h.diamond_iff.mpr (case4_diamond _ _ _ _ _ _ _ _)

/-- Three nonzero sources following the passive generator give exactly the
outside variants of (B.2), (B.3), and (B.5). -/
theorem first_passive_case2_or_case3_or_case5 (p : Parameters (Fin 4) K) (hS : StochasticRates p)
    (h0 : p.x 0 = 0) (h1 : p.x 1 ≠ 0) (h2 : p.x 2 ≠ 0) (h3 : p.x 3 ≠ 0) :
    p.Diamond ↔
      (∃ g h, SamePresentation p (case2 (p.x 1) (p.x 2) (p.x 3) g h)) ∨
      (∃ g h, SamePresentation p (case3 false (p.x 1) (p.x 2) (p.x 3) g 0 h)) ∨
      (∃ v1 v2 v3 h, SamePresentation p (case5 false (p.x 1) (p.x 2) (p.x 3) v1 v2 v3 0 h)) := by
  constructor
  · intro hd
    have hf := hS.forwardNonzero
    have hc := ((p.triangle 1 2 3).diamond_iff_typeA
      (hf.triangle (by decide) (by decide)) h1 h2 h3).mp (hd 1 2 3 (by decide) (by decide))
    have mixed {i j : Fin 4} (h0i : (0 : Fin 4) < i) (hij : i < j)
        (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
        ((p.g i 0 = p.g 0 j ∧ p.g j 0 = p.g 0 i) ∨ (p.g i 0 = 0 ∧ p.g j 0 = 0)) ∧
          p.g i j - p.g j i + p.g 0 i = p.g 0 j := by
      rcases ((p.triangle 0 i j).diamond_iff_typeB_left_zero
        (hf.triangle h0i hij) h0 hi hj).mp (hd 0 i j h0i hij) with
        ⟨h10, h20, hs⟩ | ⟨h10, h20, hs⟩
      · exact ⟨Or.inl ⟨h10, h20⟩, hs⟩
      · exact ⟨Or.inr ⟨h10, h20⟩, hs⟩
    have m12 := mixed (i := 1) (j := 2) (by decide) (by decide) h1 h2
    have m13 := mixed (i := 1) (j := 3) (by decide) (by decide) h1 h3
    have m23 := mixed (i := 2) (j := 3) (by decide) (by decide) h2 h3
    rcases hc with ⟨g13, g23, g21, g31, g32⟩ | ⟨g21, g31, g32, gs⟩
    · simp only [Parameters.triangle] at g13 g23 g21 g31 g32
      have m02 : p.g 0 2 = p.g 0 1 := by simpa only [g21, sub_self, zero_add] using m12.2.symm
      have m03 : p.g 0 3 = p.g 0 1 := by simpa only [g13, g31, sub_self, zero_add] using m13.2.symm
      have hrates :
          (p.g 1 0 = p.g 0 1 ∧ p.g 2 0 = p.g 0 1 ∧ p.g 3 0 = p.g 0 1) ∨
            (p.g 1 0 = 0 ∧ p.g 2 0 = 0 ∧ p.g 3 0 = 0) := by
        have h := hf 0 1 (by decide)
        rcases m12.1 with ⟨m10, m20⟩ | ⟨m10, m20⟩ <;>
          rcases m13.1 with ⟨n10, m30⟩ | ⟨n10, m30⟩
        · exact Or.inl ⟨m10.trans m02, m20, m30⟩
        · exact (h (m02.symm.trans (m10.symm.trans n10))).elim
        · exact (h (m03.symm.trans (n10.symm.trans m10))).elim
        · exact Or.inr ⟨m10, m20, m30⟩
      rcases hrates with ⟨m10, m20, m30⟩ | ⟨m10, m20, m30⟩
      · left
        refine ⟨p.g 1 2, p.g 0 1, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | rfl | exact h0
        · intro i j hne
          fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
            simp [case2, singlePassive, rateTable, g13, g23, g21, g31, g32, m02, m03, m10, m20, m30]
      · right
        left
        refine ⟨p.g 1 2, p.g 0 1, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | rfl | exact h0
        · intro i j hne
          fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
            simp [case3, singlePassive, rateTable, g13, g23, g21, g31, g32, m02, m03, m10, m20, m30]
    · simp only [Parameters.triangle] at g21 g31 g32 gs
      have hne : p.g 0 2 ≠ p.g 0 3 := by
        intro heq
        apply hf 2 3 (by decide)
        have h := m23.2
        rw [g32, sub_zero, heq] at h
        linear_combination h
      have hrates : p.g 1 0 = 0 ∧ p.g 2 0 = 0 ∧ p.g 3 0 = 0 := by
        rcases m12.1 with ⟨m10, m20⟩ | ⟨m10, m20⟩ <;>
          rcases m13.1 with ⟨n10, m30⟩ | ⟨n10, m30⟩
        · exact (hne (m10.symm.trans n10)).elim
        · exact (hf 0 2 (by decide) (m10.symm.trans n10)).elim
        · exact (hf 0 3 (by decide) (n10.symm.trans m10)).elim
        · exact ⟨m10, m20, m30⟩
      rcases hrates with ⟨m10, m20, m30⟩
      have h12 : p.g 1 2 = p.g 1 3 - p.g 2 3 := by linear_combination -gs
      have h01 : p.g 0 1 = p.g 0 3 - p.g 1 3 := by
        have h := m13.2
        linear_combination h + g31
      have h02 : p.g 0 2 = p.g 0 3 - p.g 2 3 := by
        have h := m23.2
        linear_combination h + g32
      right
      right
      refine ⟨p.g 1 3, p.g 2 3, 0, p.g 0 3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h0
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [case5, singlePassive, rateTable, g21, g31, g32, m10, m20, m30, h12, h01, h02]
  · rintro (⟨g, h, hp⟩ | ⟨g, h, hp⟩ | ⟨v1, v2, v3, h, hp⟩)
    · exact hp.diamond_iff.mpr (case2_diamond _ _ _ _ _)
    · exact hp.diamond_iff.mpr (case3_diamond false _ _ _ _ _ _)
    · exact hp.diamond_iff.mpr (case5_diamond false _ _ _ _ _ _ _ _)

end OrderedField

section InteriorPassive

variable [Field K] [CharZero K]

/- With index 1 passive, the bidirectional branch is (B.2) with the
passive generator after the first active one. Its coefficients are
unchanged by that choice of order. The other branches are (B.3) and (B.5). -/
theorem second_passive_case2_or_case3_or_case5 (p : Parameters (Fin 4) K)
    (hf : p.ForwardNonzero) (h0 : p.x 0 ≠ 0) (h1 : p.x 1 = 0)
    (h2 : p.x 2 ≠ 0) (h3 : p.x 3 ≠ 0) :
    p.Diamond ↔
      (∃ g h, SamePresentation p (singlePassive true (p.x 0) (p.x 2) (p.x 3)
        (g, g) (g, g) (g, g) (h, h) (h, h) (h, h))) ∨
      (∃ g plus minus, SamePresentation p (case3 true (p.x 0) (p.x 2) (p.x 3) g plus minus)) ∨
      (∃ v0 v2 v3 plus minus, SamePresentation p
        (case5 true (p.x 0) (p.x 2) (p.x 3) v0 v2 v3 plus minus)) := by
  constructor
  · intro hd
    have hc := ((p.triangle 0 2 3).diamond_iff_typeA
      (hf.triangle (by decide) (by decide)) h0 h2 h3).mp (hd 0 2 3 (by decide) (by decide))
    have mid (j : Fin 4) (hj : 1 < j) (hx : p.x j ≠ 0) :
        p.g 1 0 = p.g j 1 ∧ ((p.g 0 1 = p.g 1 j) ∨ p.g 1 0 = 0) := by
      rcases ((p.triangle 0 1 j).diamond_iff_typeB_middle_zero h0 h1 hx).mp
        (hd 0 1 j (by decide) hj) with ⟨hr, hs, _⟩ | ⟨hr, hz⟩
      · exact ⟨hr, Or.inl hs⟩
      · exact ⟨hr.trans hz.symm, Or.inr hr⟩
    have m2 := mid 2 (by decide) h2
    have m3 := mid 3 (by decide) h3
    have mixed : ((p.g 2 1 = p.g 1 3 ∧ p.g 3 1 = p.g 1 2) ∨
        (p.g 2 1 = 0 ∧ p.g 3 1 = 0)) ∧ p.g 2 3 - p.g 3 2 + p.g 1 2 = p.g 1 3 := by
      rcases ((p.triangle 1 2 3).diamond_iff_typeB_left_zero
        (hf.triangle (by decide) (by decide)) h1 h2 h3).mp
        (hd 1 2 3 (by decide) (by decide)) with ⟨hr, hs, he⟩ | ⟨hr, hs, he⟩
      · exact ⟨Or.inl ⟨hr, hs⟩, he⟩
      · exact ⟨Or.inr ⟨hr, hs⟩, he⟩
    rcases hc with ⟨g03, g23, g20, g30, g32⟩ | ⟨g20, g30, g32, gs⟩
    · simp only [Parameters.triangle] at g03 g23 g20 g30 g32
      have g13 : p.g 1 3 = p.g 1 2 := by
        simpa only [g23, g32, sub_self, zero_add] using mixed.2.symm
      rcases mixed.1 with ⟨g21, g31⟩ | ⟨g21, g31⟩
      · left
        have g10 : p.g 1 0 = p.g 1 2 := m2.1.trans (g21.trans g13)
        have g01 : p.g 0 1 = p.g 1 2 := m2.2.resolve_right fun e =>
          hf 1 2 (by decide) (g10.symm.trans e)
        refine ⟨p.g 0 2, p.g 1 2, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | rfl | exact h1
        · intro i j hne
          fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
            simp [singlePassive, rateTable, g03, g23, g20, g30, g32, g13, g21, g31, g10, g01]
      · right
        left
        have g10 : p.g 1 0 = 0 := m2.1.trans g21
        refine ⟨p.g 0 2, p.g 0 1, p.g 1 2, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | rfl | exact h1
        · intro i j hne
          fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
            simp [case3, singlePassive, rateTable, g03, g23, g20, g30, g32, g13, g21, g31, g10]
    · simp only [Parameters.triangle] at g20 g30 g32 gs
      have hr : p.g 2 1 = 0 ∧ p.g 3 1 = 0 := by
        rcases mixed.1 with ⟨g21, g31⟩ | h
        · have he : p.g 1 2 = p.g 1 3 := g31.symm.trans (m3.1.symm.trans (m2.1.trans g21))
          have h := mixed.2
          rw [g32, sub_zero, he] at h
          exact (hf 2 3 (by decide) (by linear_combination h)).elim
        · exact h
      obtain ⟨g21, g31⟩ := hr
      have g10 : p.g 1 0 = 0 := m2.1.trans g21
      have g02 : p.g 0 2 = p.g 0 3 - p.g 2 3 := by linear_combination -gs
      have g12 : p.g 1 2 = p.g 1 3 - p.g 2 3 := by
        have h := mixed.2
        linear_combination h + g32
      right
      right
      refine ⟨p.g 0 3, p.g 2 3, 0, p.g 0 1, p.g 1 3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h1
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [case5, singlePassive, rateTable, g20, g30, g32, g21, g31, g10, g02, g12]
  · rintro (⟨g, h, hp⟩ | ⟨g, plus, minus, hp⟩ | ⟨v0, v2, v3, plus, minus, hp⟩)
    · apply hp.diamond_iff.mpr
      rw [Parameters.diamond_fin_four_iff]
      simp [singlePassive, rateTable, Parameters.triangle, Triangle.Diamond,
        Triangle.lambda01, Triangle.lambda02, Triangle.lambda12]
    · exact hp.diamond_iff.mpr (case3_diamond true _ _ _ _ _ _)
    · exact hp.diamond_iff.mpr (case5_diamond true _ _ _ _ _ _ _ _)

end InteriorPassive

section FirstSource

variable [Field K]

/-- The coordinates of (B.9), (B.23), and (B.25) for a source at the least index. -/
theorem single_first_same_cFirst (p : Parameters (Fin 4) K)
    (hx : ∀ i, i ≠ 0 → p.x i = 0) :
    SamePresentation p (cFirst (p.x 0) (p.g 0 1) (p.g 0 2) (p.g 0 3)
      (p.g 0 1 - p.g 1 0) (p.g 0 2 - p.g 2 0) (p.g 0 3 - p.g 3 0)
      (p.g 1 2, p.g 2 1) (p.g 1 3, p.g 3 1) (p.g 2 3, p.g 3 2)) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> first | rfl | exact hx _ (by decide)
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | rfl | simp [cFirst, rateTable]

/-- The three possible locations of a pair with equal offsets among the
three passive generators, and the two extreme cases with one or three blocks. -/
inductive FirstSourceBlocks where
  | oneBlock
  | threeSingletons
  | pair12
  | pair13
  | pair23

/-- Compatibility of passive offsets and reverse rates with the chosen blocks.
In the last three cases the unmatched index is the singleton. -/
def FirstSourceBlocks.Compatible (shape : FirstSourceBlocks) (d1 d2 d3 r21 r31 r32 : K) : Prop :=
  match shape with
  | .oneBlock => d1 = d2 ∧ d1 = d3
  | .threeSingletons => r21 = 0 ∧ r31 = 0 ∧ r32 = 0
  | .pair12 => d1 = d2 ∧ r31 = 0 ∧ r32 = 0
  | .pair13 => d1 = d3 ∧ r21 = 0 ∧ r32 = 0
  | .pair23 => d2 = d3 ∧ r21 = 0 ∧ r31 = 0

theorem firstSourceBlocks_iff (d1 d2 d3 r21 r31 r32 : K) :
    (∃ shape : FirstSourceBlocks, shape.Compatible d1 d2 d3 r21 r31 r32) ↔
      (r21 = 0 ∨ d1 = d2) ∧ (r31 = 0 ∨ d1 = d3) ∧ (r32 = 0 ∨ d2 = d3) := by
  classical
  constructor
  · rintro ⟨shape, h⟩
    cases shape <;> simp only [FirstSourceBlocks.Compatible] at h <;> aesop
  · rintro ⟨h12, h13, h23⟩
    by_cases e12 : d1 = d2
    · by_cases e13 : d1 = d3
      · exact ⟨.oneBlock, e12, e13⟩
      · exact ⟨.pair12, e12, h13.resolve_right e13,
          h23.resolve_right (fun e => e13 (e12.trans e))⟩
    · by_cases e13 : d1 = d3
      · exact ⟨.pair13, e13, h12.resolve_right e12,
          h23.resolve_right (fun e => e12 (e13.trans e.symm))⟩
      · by_cases e23 : d2 = d3
        · exact ⟨.pair23, e23, h12.resolve_right e12, h13.resolve_right e13⟩
        · exact ⟨.threeSingletons, h12.resolve_right e12, h13.resolve_right e13,
            h23.resolve_right e23⟩

/-- A complete finite test in the slice with a sole source at index 0.
The two interleavings in (B.24) realize the pair12 and pair13 branches.
The pair23 branch corresponds to a singleton before the connected pair. -/
theorem single_first_diamond_iff (p : Parameters (Fin 4) K) (h0 : p.x 0 ≠ 0)
    (hx : ∀ i, i ≠ 0 → p.x i = 0) :
    p.Diamond ↔ ∃ shape : FirstSourceBlocks, shape.Compatible
      (p.g 0 1 - p.g 1 0) (p.g 0 2 - p.g 2 0) (p.g 0 3 - p.g 3 0)
      (p.g 2 1) (p.g 3 1) (p.g 3 2) := by
  rw [(single_first_same_cFirst p hx).diamond_iff, cFirst_diamond_iff _ _ _ _ _ _ _ _ _ _ h0,
    firstSourceBlocks_iff]

/-- The same finite classification at any source position. The remaining
three indices occur in their original order via `Fin.succAbove`. -/
theorem single_source_diamond_iff (p : Parameters (Fin 4) K) (i : Fin 4)
    (hi : p.x i ≠ 0) (hx : ∀ a, a ≠ i → p.x a = 0) :
    let d := fun a : Fin 3 => p.g i (i.succAbove a) - p.g (i.succAbove a) i
    let r := fun a b : Fin 3 => p.g (i.succAbove b) (i.succAbove a)
    p.Diamond ↔ ∃ shape : FirstSourceBlocks, shape.Compatible (d 0) (d 1) (d 2)
      (r 0 1) (r 0 2) (r 1 2) := by
  let d := fun a : Fin 3 => p.g i (i.succAbove a) - p.g (i.succAbove a) i
  let r := fun a b : Fin 3 => p.g (i.succAbove b) (i.succAbove a)
  change p.Diamond ↔ ∃ shape : FirstSourceBlocks, shape.Compatible (d 0) (d 1) (d 2)
    (r 0 1) (r 0 2) (r 1 2)
  rw [p.diamond_iff_single_source i hi hx, firstSourceBlocks_iff]
  constructor
  · intro hc
    have equal_of_reverse {a b : Fin 3} (hab : a < b) : r a b = 0 ∨ d a = d b := by
      by_cases hr : r a b = 0
      · exact Or.inl hr
      · exact Or.inr (hc _ _ (Fin.strictMono_succAbove i hab)
          (Fin.succAbove_ne i a) (Fin.succAbove_ne i b) hr)
    exact ⟨equal_of_reverse (by decide), equal_of_reverse (by decide), equal_of_reverse (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ a b hab ha hb hr
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    have hab' := (Fin.strictMono_succAbove i).lt_iff_lt.mp hab
    change r a' b' ≠ 0 at hr
    change d a' = d b'
    fin_cases a' <;> fin_cases b' <;>
      first | exact ((by decide : ¬ _) hab').elim | exact h01.resolve_left hr |
        exact h02.resolve_left hr | exact h12.resolve_left hr

end FirstSource
section Omission

variable [Field K]

/-- Relabel a table by a permutation. Admissibility in the relabelled order
is a separate condition. -/
def relabel (p : Parameters (Fin 4) K) (e : Equiv.Perm (Fin 4)) : Parameters (Fin 4) K where
  x i := p.x (e i)
  g i j := p.g (e i) (e j)

/-- Necessary source-position condition shared by the displayed cases,
also including their reflected versions. -/
def DisplayedSourcePositions (p : Parameters (Fin 4) K) : Prop :=
  ∀ i, p.x i ≠ 0 → (∀ j, j ≠ i → p.x j = 0) → i = 0 ∨ i = 3

theorem displayedSourcePositions_of_two_active {p : Parameters (Fin 4) K}
    {a b : Fin 4} (hab : a ≠ b) (ha : p.x a ≠ 0) (hb : p.x b ≠ 0) :
    DisplayedSourcePositions p := by
  intro i _ h
  by_cases e : a = i
  · exact (hb (h b (fun e' => hab (e.trans e'.symm)))).elim
  · exact (ha (h a e)).elim

theorem displayedSourcePositions_of_zero_source {p : Parameters (Fin 4) K}
    (h : ∀ i, p.x i = 0) : DisplayedSourcePositions p :=
  fun i hi _ => (hi (h i)).elim

theorem displayedSourcePositions_of_first {p : Parameters (Fin 4) K}
    (h : ∀ i, i ≠ 0 → p.x i = 0) : DisplayedSourcePositions p := by
  intro i hi _
  exact Or.inl (Classical.byContradiction (fun hne => hi (h i hne)))

theorem displayedSourcePositions_reflect {p : Parameters (Fin 4) K}
    (h : DisplayedSourcePositions p) : DisplayedSourcePositions (reflect p) := by
  intro i hi hother
  have hxi : p.x i.rev ≠ 0 := by simpa [reflect] using hi
  have hothers (j : Fin 4) (hj : j ≠ i.rev) : p.x j = 0 := by
    have hne : j.rev ≠ i := fun e => hj (by simpa only [Fin.rev_rev] using congrArg Fin.rev e)
    simpa [reflect] using hother j.rev hne
  rcases h i.rev hxi hothers with e | e
  · right
    have hrev : i = (0 : Fin 4).rev := by simpa only [Fin.rev_rev] using congrArg Fin.rev e
    exact hrev.trans (by decide)
  · left
    have hrev : i = (3 : Fin 4).rev := by simpa only [Fin.rev_rev] using congrArg Fin.rev e
    exact hrev.trans (by decide)

/-- Every forward rate is 1, every reverse rate is 0, and the sole source
is at the second index of the forced order. -/
def interiorSourceTable : Parameters (Fin 4) K where
  x i := if i = 1 then 1 else 0
  g i j := if i < j then 1 else 0

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem interiorSourceTable_admissible :
    StochasticRates (interiorSourceTable : Parameters (Fin 4) K) ∧
      (interiorSourceTable : Parameters (Fin 4) K).Diamond := by
  constructor
  · intro i j h
    simp [interiorSourceTable, h, not_lt_of_gt h]
  · rw [Parameters.diamond_fin_four_iff]
    norm_num [interiorSourceTable, Parameters.triangle, Triangle.Diamond, Triangle.lambda01,
      Triangle.lambda02, Triangle.lambda12]

omit [IsStrictOrderedRing K] in
/-- An admissible ordering of this table is forced by its rate directions. -/
theorem interiorSource_relabel_eq_id (e : Equiv.Perm (Fin 4))
    (hS : StochasticRates (relabel (interiorSourceTable : Parameters (Fin 4) K) e)) :
    ∀ i, e i = i := by
  have strict : StrictMono e := by
    intro a b hab
    have hp := (hS a b hab).1
    by_contra h
    simp [relabel, interiorSourceTable, h] at hp
  have h01 := strict (show (0 : Fin 4) < 1 by decide)
  have h12 := strict (show (1 : Fin 4) < 2 by decide)
  have h23 := strict (show (2 : Fin 4) < 3 by decide)
  intro a
  apply Fin.ext
  fin_cases a
  · change (e 0).val = 0
    omega
  · change (e 1).val = 1
    omega
  · change (e 2).val = 2
    omega
  · change (e 3).val = 3
    omega

/-- A positive-rate, Diamond-compatible table cannot be matched to any
displayed source pattern by a permutation admitting positive forward rates.
The reflected displayed patterns are covered by
`displayedSourcePositions_reflect`. -/
theorem interiorSource_not_displayed (q : Parameters (Fin 4) K)
    (hS : StochasticRates q) (hpattern : DisplayedSourcePositions q)
    (e : Equiv.Perm (Fin 4)) :
    ¬ SamePresentation (relabel interiorSourceTable e) q := by
  intro same
  have order := interiorSource_relabel_eq_id e (same.stochasticRates_iff.mpr hS)
  have h1 : q.x 1 ≠ 0 := by
    rw [← same.1 1]
    simp [relabel, interiorSourceTable, order]
  have hzero (j : Fin 4) (hj : j ≠ 1) : q.x j = 0 := by
    rw [← same.1 j]
    simp [relabel, interiorSourceTable, order, hj]
  have h := hpattern 1 h1 hzero
  exact (by decide : ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3)) h

/-- The omitted table is a genuine PBW presentation. -/
theorem interiorSource_orderedWords_linearIndependent :
    LinearIndependent K (interiorSourceTable : Parameters (Fin 4) K).orderedWord :=
  ((interiorSourceTable : Parameters (Fin 4) K).orderedWords_linearIndependent_iff_diamond
    interiorSourceTable_admissible.1.forwardNonzero).mpr interiorSourceTable_admissible.2

end Omission

section DisplayedCases

variable [Field K]

/-- Presentations in the displayed Appendix B list, with every declared active
coefficient nonzero. Rates are arbitrary here: admissibility is a separate
condition. Reflection includes the opposite-handed presentations. -/
inductive DisplayedCase : Parameters (Fin 4) K → Prop
  | case1 {x0 x1 x2 x3 g : K} (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case1 x0 x1 x2 x3 g)
  | case2 {x1 x2 x3 g h : K} (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case2 x1 x2 x3 g h)
  | case3 (interleaved : Bool) {x1 x2 x3 g plus minus : K}
      (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case3 interleaved x1 x2 x3 g plus minus)
  | case4 {x0 x1 x2 x3 v0 v1 v2 v3 : K}
      (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case4 x0 x1 x2 x3 v0 v1 v2 v3)
  | case5 (interleaved : Bool) {x1 x2 x3 v1 v2 v3 plus minus : K}
      (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case5 interleaved x1 x2 x3 v1 v2 v3 plus minus)
  | case6 {x0 x3 g delta h f : K} {middle : K × K} (h0 : x0 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case6 x0 x3 g delta h f middle)
  | case7 {x0 x3 g delta plus minus cross reverse : K} (h0 : x0 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (bTwoMiddle x0 x3 g delta plus plus cross minus minus reverse)
  | case8 {x2 x3 g delta h cross reverse : K} (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (leftBlend false false x2 x3 g delta h h cross reverse)
  | case9 {x0 f1 f2 f3 delta : K} {p12 p13 p23 : K × K} (h0 : x0 ≠ 0) :
      DisplayedCase (cFirst x0 f1 f2 f3 delta delta delta p12 p13 p23)
  | case10 (p01 p02 p03 p12 p13 p23 : K × K) :
      DisplayedCase (rateTable 0 0 0 0 p01 p02 p03 p12 p13 p23)
  | case11 (firstB1 : Bool) {x0 x3 g delta h plus minus cross : K} (h0 : x0 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case11 firstB1 x0 x3 g delta h plus minus cross 0)
  | case12 {x0 x3 g delta f01 f02 f12 f13 f23 : K} (h0 : x0 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (bTwoMiddle x0 x3 g delta f01 f02 f12 f13 f23 0)
  | case13 (leftB1 : Bool) {x2 x3 g delta h f cross : K} (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (leftBlend leftB1 (!leftB1) x2 x3 g delta h f cross 0)
  | case14 {x2 x3 g delta h f cross : K} (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (leftBlend false false x2 x3 g delta h f cross 0)
  | case15 {x1 x2 g delta h f cross : K} (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) :
      DisplayedCase (case15 x1 x2 g delta h f cross 0)
  | case16 {x1 x3 g delta plus minus h cross : K} (h1 : x1 ≠ 0) (h3 : x3 ≠ 0) :
      DisplayedCase (case16 x1 x3 g delta plus minus h cross 0)
  | case17 (interleaved : Bool) {x0 f1 f2 f3 delta e cross1 cross2 : K} {sameBlock : K × K}
      (h0 : x0 ≠ 0) :
      DisplayedCase (case17 interleaved x0 f1 f2 f3 delta e cross1 cross2 sameBlock)
  | case18 {x0 f1 f2 f3 d1 d2 d3 q12 q13 q23 : K} (h0 : x0 ≠ 0) :
      DisplayedCase (cFirst x0 f1 f2 f3 d1 d2 d3 (q12, 0) (q13, 0) (q23, 0))
  | reflect {p : Parameters (Fin 4) K} : DisplayedCase p → DisplayedCase (reflect p)

/-- The rate parameters cannot change the support obstruction shared by
the displayed families with their indicated sources. -/
theorem DisplayedCase.sourcePositions {p : Parameters (Fin 4) K} (hp : DisplayedCase p) :
    DisplayedSourcePositions p := by
  induction hp with
  | case1 h0 h1 _ _ => exact displayedSourcePositions_of_two_active (a := 0) (b := 1) (by decide) h0 h1
  | case2 h1 h2 _ => exact displayedSourcePositions_of_two_active (a := 1) (b := 2) (by decide) h1 h2
  | case3 interleaved _ h2 h3 =>
      cases interleaved <;> exact displayedSourcePositions_of_two_active
        (a := 2) (b := 3) (by decide) h2 h3
  | case4 h0 h1 _ _ => exact displayedSourcePositions_of_two_active (a := 0) (b := 1) (by decide) h0 h1
  | case5 interleaved _ h2 h3 =>
      cases interleaved <;> exact displayedSourcePositions_of_two_active
        (a := 2) (b := 3) (by decide) h2 h3
  | case6 h0 h3 => exact displayedSourcePositions_of_two_active (a := 0) (b := 3) (by decide) h0 h3
  | case7 h0 h3 => exact displayedSourcePositions_of_two_active (a := 0) (b := 3) (by decide) h0 h3
  | case8 h2 h3 => exact displayedSourcePositions_of_two_active (a := 2) (b := 3) (by decide) h2 h3
  | case9 _ =>
      apply displayedSourcePositions_of_first
      intro i hi
      fin_cases i <;> first | rfl | exact (hi rfl).elim
  | case10 _ _ _ _ _ _ =>
      apply displayedSourcePositions_of_zero_source
      intro i
      fin_cases i <;> rfl
  | case11 firstB1 h0 h3 =>
      cases firstB1 <;> exact displayedSourcePositions_of_two_active
        (a := 0) (b := 3) (by decide) h0 h3
  | case12 h0 h3 => exact displayedSourcePositions_of_two_active (a := 0) (b := 3) (by decide) h0 h3
  | case13 _ h2 h3 => exact displayedSourcePositions_of_two_active (a := 2) (b := 3) (by decide) h2 h3
  | case14 h2 h3 => exact displayedSourcePositions_of_two_active (a := 2) (b := 3) (by decide) h2 h3
  | case15 h1 h2 => exact displayedSourcePositions_of_two_active (a := 1) (b := 2) (by decide) h1 h2
  | case16 h1 h3 => exact displayedSourcePositions_of_two_active (a := 1) (b := 3) (by decide) h1 h3
  | case17 interleaved _ =>
      cases interleaved <;> apply displayedSourcePositions_of_first <;>
        intro i hi <;> fin_cases i <;> first | rfl | exact (hi rfl).elim
  | case18 _ =>
      apply displayedSourcePositions_of_first
      intro i hi
      fin_cases i <;> first | rfl | exact (hi rfl).elim
  | reflect _ ih => exact displayedSourcePositions_reflect ih

/-- Every member of the displayed list satisfies all Diamond equations. -/
theorem DisplayedCase.diamond {p : Parameters (Fin 4) K} (hp : DisplayedCase p) :
    p.Diamond := by
  induction hp with
  | case1 _ _ _ _ => exact case1_diamond _ _ _ _ _
  | case2 _ _ _ => exact case2_diamond _ _ _ _ _
  | case3 interleaved _ _ _ => exact case3_diamond interleaved _ _ _ _ _ _
  | case4 _ _ _ _ => exact case4_diamond _ _ _ _ _ _ _ _
  | case5 interleaved _ _ _ => exact case5_diamond interleaved _ _ _ _ _ _ _ _
  | case6 _ _ => exact case6_diamond _ _ _ _ _ _ _
  | case7 h0 h3 => exact case7_diamond _ _ _ _ _ _ _ _ h0 h3
  | case8 _ _ => exact case8_diamond _ _ _ _ _ _ _
  | case9 h0 => exact case9_diamond _ _ _ _ _ _ _ _ h0
  | case10 _ _ _ _ _ _ => exact case10_diamond _ _ _ _ _ _
  | case11 firstB1 h0 h3 => exact case11_diamond firstB1 _ _ _ _ _ _ _ _ h0 h3
  | case12 h0 h3 => exact bTwoMiddle_B14 _ _ _ _ _ _ _ _ _ h0 h3
  | case13 leftB1 _ _ => exact case13_diamond leftB1 _ _ _ _ _ _ _
  | case14 _ _ => exact case14_diamond _ _ _ _ _ _ _
  | case15 h1 _ => exact case15_diamond _ _ _ _ _ _ _ h1
  | case16 h1 h3 => exact case16_diamond _ _ _ _ _ _ _ _ h1 h3
  | case17 interleaved h0 => exact case17_diamond interleaved _ _ _ _ _ _ _ _ _ h0
  | case18 h0 => exact case18_diamond _ _ _ _ _ _ _ _ _ _ h0
  | reflect _ ih => exact reflect_diamond ih

/-- The interior-source example cannot agree with any member of the displayed
list under an admissible permutation. -/
theorem interiorSource_not_displayedCase [LinearOrder K] [IsStrictOrderedRing K]
    (q : Parameters (Fin 4) K) (hS : StochasticRates q) (hq : DisplayedCase q)
    (e : Equiv.Perm (Fin 4)) :
    ¬ SamePresentation (relabel interiorSourceTable e) q :=
  interiorSource_not_displayed q hS hq.sourcePositions e

/-- With both endpoints active, the two inactive generators occur in the
middle. The whole slice is covered by (B.6), (B.7), (B.11), and (B.13),
including the two orders of the blend. -/
theorem active_endpoints_same_displayedCase (p : Parameters (Fin 4) K)
    (hf : p.ForwardNonzero) (h0 : p.x 0 ≠ 0) (h1 : p.x 1 = 0)
    (h2 : p.x 2 = 0) (h3 : p.x 3 ≠ 0) (hd : p.Diamond) :
    ∃ q, DisplayedCase q ∧ SamePresentation p q := by
  let delta := p.g 0 3 - p.g 3 0
  have core : p.g 3 0 = p.g 0 3 - delta := by simp [delta]
  have mixed (i : Fin 4) (h0i : 0 < i) (hi3 : i < 3) (hi : p.x i = 0) :
      (p.g i 0 = p.g 3 i ∧ p.g 0 i = p.g i 3 ∧
        p.g 0 i - p.g i 0 = delta) ∨ (p.g i 0 = 0 ∧ p.g 3 i = 0) := by
    rcases ((p.triangle 0 i 3).diamond_iff_typeB_middle_zero h0 hi h3).mp
      (hd 0 i 3 h0i hi3) with ⟨hr, hf, he⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hr, hf, he.symm⟩
    · exact Or.inr ⟨ha, hb⟩
  have bothB1 (b1 : p.g 1 0 = p.g 3 1 ∧ p.g 0 1 = p.g 1 3 ∧
        p.g 0 1 - p.g 1 0 = delta)
      (b2 : p.g 2 0 = p.g 3 2 ∧ p.g 0 2 = p.g 2 3 ∧
        p.g 0 2 - p.g 2 0 = delta) :
      ∃ q, DisplayedCase q ∧ SamePresentation p q := by
    obtain ⟨ha, hb, hc⟩ := b1
    obtain ⟨hd, he, hh⟩ := b2
    have h10 : p.g 1 0 = p.g 0 1 - delta := by linear_combination -hc
    have h20 : p.g 2 0 = p.g 0 2 - delta := by linear_combination -hh
    refine ⟨case6 (p.x 0) (p.x 3) (p.g 0 3) delta (p.g 0 1) (p.g 0 2)
      (p.g 1 2, p.g 2 1), .case6 h0 h3, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | rfl | exact h1 | exact h2
    · intro i j hne
      fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
        simp [case6, rateTable, core, ← ha, ← hb, ← hd, ← he, h10, h20]
  have offset {i : Fin 4} (hi : p.x i ≠ 0) (h21 : p.g 2 1 ≠ 0) :
      p.g i 1 - p.g 1 i = p.g i 2 - p.g 2 i :=
    p.mixedDifference_eq_of_inactiveEdge hd hi
      ⟨h1, h2, by decide, hf 1 2 (by decide), h21⟩
  rcases mixed 1 (by decide) (by decide) h1 with b1 | ⟨h10, h31⟩ <;>
    rcases mixed 2 (by decide) (by decide) h2 with b2 | ⟨h20, h32⟩
  · exact bothB1 b1 b2
  · by_cases h21 : p.g 2 1 = 0
    · obtain ⟨hr, hforward, he⟩ := b1
      have h10 : p.g 1 0 = p.g 0 1 - delta := by linear_combination -he
      refine ⟨case11 true (p.x 0) (p.x 3) (p.g 0 3) delta (p.g 0 1)
        (p.g 0 2) (p.g 2 3) (p.g 1 2) 0, .case11 true h0 h3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h1 | exact h2
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [case11, rateTable, core, ← hr, ← hforward, h10, h20, h32, h21]
    · have hl := offset h0 h21
      have hu := offset h3 h21
      have hl' : p.g 0 2 = delta := by linear_combination -hl + b1.2.2 + h20
      have hu' : p.g 2 3 = delta := by
        linear_combination hu + b1.1 - b1.2.1 + b1.2.2 + h32
      exact bothB1 b1 ⟨h20.trans h32.symm, hl'.trans hu'.symm, by simpa [h20] using hl'⟩
  · by_cases h21 : p.g 2 1 = 0
    · obtain ⟨hr, hforward, he⟩ := b2
      have h20 : p.g 2 0 = p.g 0 2 - delta := by linear_combination -he
      refine ⟨case11 false (p.x 0) (p.x 3) (p.g 0 3) delta (p.g 0 2)
        (p.g 0 1) (p.g 1 3) (p.g 1 2) 0, .case11 false h0 h3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h1 | exact h2
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [case11, rateTable, core, ← hr, ← hforward, h20, h10, h31, h21]
    · have hl := offset h0 h21
      have hu := offset h3 h21
      have hl' : p.g 0 1 = delta := by linear_combination hl + b2.2.2 + h10
      have hu' : p.g 1 3 = delta := by
        linear_combination -hu + b2.1 - b2.2.1 + b2.2.2 + h31
      exact bothB1 ⟨h10.trans h31.symm, hl'.trans hu'.symm, by simpa [h10] using hl'⟩ b2
  · by_cases h21 : p.g 2 1 = 0
    · refine ⟨bTwoMiddle (p.x 0) (p.x 3) (p.g 0 3) delta (p.g 0 1) (p.g 0 2)
        (p.g 1 2) (p.g 1 3) (p.g 2 3) 0, .case12 h0 h3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h1 | exact h2
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [bTwoMiddle, core, h10, h20, h31, h32, h21]
    · have hl : p.g 0 1 = p.g 0 2 := by simpa only [h10, h20, sub_zero] using offset h0 h21
      have hu : p.g 1 3 = p.g 2 3 := by
        have h := offset h3 h21
        linear_combination -h + h31 - h32
      refine ⟨bTwoMiddle (p.x 0) (p.x 3) (p.g 0 3) delta (p.g 0 1) (p.g 0 1)
        (p.g 1 2) (p.g 1 3) (p.g 1 3) (p.g 2 1), .case7 h0 h3, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | rfl | exact h1 | exact h2
      · intro i j hne
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
          simp [bTwoMiddle, core, h10, h20, h31, h32, ← hl, ← hu]

/-- On the endpoint-active slice, the displayed rate tables are necessary
and sufficient for the Diamond equations. -/
theorem active_endpoints_diamond_iff_displayedCase (p : Parameters (Fin 4) K)
    (hf : p.ForwardNonzero) (h0 : p.x 0 ≠ 0) (h1 : p.x 1 = 0)
    (h2 : p.x 2 = 0) (h3 : p.x 3 ≠ 0) :
    p.Diamond ↔ ∃ q, DisplayedCase q ∧ SamePresentation p q := by
  constructor
  · exact active_endpoints_same_displayedCase p hf h0 h1 h2 h3
  · rintro ⟨q, hq, hp⟩
    exact hp.diamond_iff.mpr hq.diamond

/-- A table whose forward rates are all 1 and whose reverse rates all vanish. -/
def UniformDirectedRates (p : Parameters (Fin 4) K) : Prop :=
  ∀ i j, i < j → p.g i j = 1 ∧ p.g j i = 0

/-- In the displayed families, the uniform directed rates force both
interior source coefficients to vanish. The proof also covers the
reflected families. -/
theorem DisplayedCase.interior_sources_zero_of_uniformRates {p : Parameters (Fin 4) K}
    (hp : DisplayedCase p) (hr : UniformDirectedRates p) : p.x 1 = 0 ∧ p.x 2 = 0 := by
  have noSymmetric (r : K) (h : r = 1 ∧ r = 0) : False := one_ne_zero (h.1.symm.trans h.2)
  have noAdditive (a b c : K) (ha : a - b = 1) (hb : b - c = 1) (hc : a - c = 1) : False := by
    apply one_ne_zero (α := K)
    linear_combination hc - ha - hb
  have noOutside (g h delta : K) (ha : h - delta = 1) (hb : h = 1)
      (hc : g = 1) (hd : g - delta = 0) : False := by
    apply one_ne_zero (α := K)
    linear_combination -ha + hb - hc + hd
  induction hp with
  | case1 _ _ _ _ =>
      exact (noSymmetric _ (hr 0 1 (by decide))).elim
  | case2 _ _ _ =>
      exact (noSymmetric _ (hr 1 2 (by decide))).elim
  | case3 interleaved _ _ _ =>
      cases interleaved <;> exact (noSymmetric _ (hr 2 3 (by decide))).elim
  | case4 _ _ _ _ =>
      exact (noAdditive _ _ _ (hr 0 1 (by decide)).1 (hr 1 2 (by decide)).1
        (hr 0 2 (by decide)).1).elim
  | case5 interleaved _ _ _ =>
      cases interleaved
      · exact (noAdditive _ _ _ (hr 1 2 (by decide)).1 (hr 2 3 (by decide)).1
          (hr 1 3 (by decide)).1).elim
      · exact (noAdditive _ _ _ (hr 0 2 (by decide)).1 (hr 2 3 (by decide)).1
          (hr 0 3 (by decide)).1).elim
  | case6 _ _ => exact ⟨rfl, rfl⟩
  | case7 _ _ => exact ⟨rfl, rfl⟩
  | case8 _ _ =>
      exact (noOutside _ _ _ (hr 0 2 (by decide)).1 (hr 0 3 (by decide)).1
        (hr 2 3 (by decide)).1 (hr 2 3 (by decide)).2).elim
  | case9 _ => exact ⟨rfl, rfl⟩
  | case10 _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | case11 firstB1 _ _ => cases firstB1 <;> exact ⟨rfl, rfl⟩
  | case12 _ _ => exact ⟨rfl, rfl⟩
  | case13 _ _ _ =>
      exact (noOutside _ _ _ (hr 0 2 (by decide)).1 (hr 0 3 (by decide)).1
        (hr 2 3 (by decide)).1 (hr 2 3 (by decide)).2).elim
  | case14 _ _ =>
      exact (noOutside _ _ _ (hr 0 2 (by decide)).1 (hr 0 3 (by decide)).1
        (hr 2 3 (by decide)).1 (hr 2 3 (by decide)).2).elim
  | case15 _ _ =>
      exact (noOutside _ _ _ (hr 0 1 (by decide)).1 (hr 0 2 (by decide)).1
        (hr 1 2 (by decide)).1 (hr 1 2 (by decide)).2).elim
  | case16 _ _ =>
      exact (noOutside _ _ _ (hr 0 1 (by decide)).1 (hr 0 3 (by decide)).1
        (hr 1 3 (by decide)).1 (hr 1 3 (by decide)).2).elim
  | case17 interleaved _ => cases interleaved <;> exact ⟨rfl, rfl⟩
  | case18 _ => exact ⟨rfl, rfl⟩
  | reflect _ ih =>
      have rates i j (hij : i < j) :=
        hr j.rev i.rev (Fin.rev_lt_rev.mpr hij)
      have h := ih (by
        intro i j hij
        simpa only [AppendixB.reflect, Fin.rev_rev] using rates i j hij)
      have h1 : (1 : Fin 4).rev = 2 := by decide
      have h2 : (2 : Fin 4).rev = 1 := by decide
      simpa only [AppendixB.reflect, h1, h2, neg_eq_zero] using And.intro h.2 h.1

/-- Specializing a displayed source coefficient to zero keeps the same
rates and can only erase a source. -/
def SourceSpecialization (p q : Parameters (Fin 4) K) : Prop :=
  (∀ i, p.x i = 0 ∨ p.x i = q.x i) ∧ ∀ i j, i ≠ j → p.g i j = q.g i j

/-- The omitted table is absent even after setting any of the displayed
source coefficients to zero. The final presentation still has to admit an
ordering with positive forward rates. -/
theorem interiorSource_not_specialization [LinearOrder K]
    (p q : Parameters (Fin 4) K) (hS : StochasticRates p) (hq : DisplayedCase q)
    (hsp : SourceSpecialization p q) (e : Equiv.Perm (Fin 4)) :
    ¬ SamePresentation (relabel interiorSourceTable e) p := by
  intro he
  have order := interiorSource_relabel_eq_id e (he.stochasticRates_iff.mpr hS)
  have rates : UniformDirectedRates q := by
    intro i j hij
    rw [← hsp.2 _ _ hij.ne, ← hsp.2 _ _ hij.ne.symm,
      ← he.2 _ _ hij.ne, ← he.2 _ _ hij.ne.symm]
    simp [relabel, interiorSourceTable, order, hij, not_lt_of_gt hij]
  have hp : p.x 1 = 1 := by
    rw [← he.1 1]
    simp [relabel, interiorSourceTable, order]
  have hzero : p.x 1 = 0 := (hsp.1 1).elim id
    (fun h => h.trans (hq.interior_sources_zero_of_uniformRates rates).1)
  exact one_ne_zero (hp.symm.trans hzero)

end DisplayedCases
end DiffusionAlgebras.AppendixB
