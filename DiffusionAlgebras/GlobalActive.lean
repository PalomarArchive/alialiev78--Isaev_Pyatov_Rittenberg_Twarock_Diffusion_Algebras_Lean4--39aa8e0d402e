module

public import DiffusionAlgebras.ThreeGenerators
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The all-active case of the higher-dimensional classification

If there are at least three generators and every source coefficient is
nonzero, the three-generator alternatives propagate to all pairs. This
gives the pure families A_I and A_II in §4.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K] (p : Parameters I K)

/-- Formula (4.1) for an algebra in which all generators are active. -/
def PureAI : Prop :=
  ∃ g : K, g ≠ 0 ∧ ∀ i j, i < j → p.g i j = g ∧ p.g j i = g

/-- Formula (4.3) restricted to the active generators. -/
def PureAII : Prop :=
  ∃ u : I → K, Function.Injective u ∧
    ∀ i j, i < j → p.g i j = u i - u j ∧ p.g j i = 0

/-- A least index and two larger indices suffice for the all-active
classification. This includes any finite ordered set with at least
three elements. -/
theorem diamond_iff_pureA [CharZero K] {o a b : I}
    (ho : ∀ i, o ≤ i) (hoa : o < a) (hab : a < b)
    (hf : p.ForwardNonzero) (hx : ∀ i, p.x i ≠ 0) :
    p.Diamond ↔ p.PureAI ∨ p.PureAII := by
  classical
  constructor
  · intro hd
    have hclass (i j k : I) (hij : i < j) (hjk : j < k) :
        (p.triangle i j k).TypeAI ∨ (p.triangle i j k).TypeAII :=
      ((p.triangle i j k).diamond_iff_typeA (hf.triangle hij hjk) (hx i) (hx j) (hx k)).mp
        (hd i j k hij hjk)
    by_cases hbase : p.g a o = 0
    · have reverse (j : I) (hoj : o < j) : p.g j o = 0 := by
        rcases lt_trichotomy a j with haj | heq | hja
        · rcases hclass o a j hoa haj with ⟨_, _, h10, _, _⟩ | ⟨_, h20, _, _⟩
          · exact (hf o a hoa (h10.symm.trans hbase)).elim
          · exact h20
        · subst j
          exact hbase
        · rcases hclass o j a hoj hja with ⟨_, _, _, h20, _⟩ | ⟨h10, _, _, _⟩
          · exact (hf o j hoj (h20.symm.trans hbase)).elim
          · exact h10
      let potential (i : I) := if i = o then 0 else -p.g o i
      have rates (i j : I) (hij : i < j) :
          p.g i j = potential i - potential j ∧ p.g j i = 0 := by
        by_cases hi : i = o
        · subst i
          exact ⟨by simp [potential, ne_of_gt hij], reverse j hij⟩
        · have hoi := lt_of_le_of_ne (ho i) (Ne.symm hi)
          have hoj := lt_trans hoi hij
          rcases hclass o i j hoi hij with ⟨_, _, h10, _, _⟩ | ⟨_, _, h21, hadd⟩
          · exact (hf o i hoi (h10.symm.trans (reverse i hoi))).elim
          · refine ⟨?_, h21⟩
            change p.g o j = p.g o i + p.g i j at hadd
            simp only [potential, hi, ne_of_gt hoj, ite_false]
            linear_combination -hadd
      refine Or.inr ⟨potential, ?_, rates⟩
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hf i j hlt (by rw [(rates i j hlt).1, heq, sub_self])
      · exact hf j i hgt (by rw [(rates j i hgt).1, heq, sub_self])
    · have anchorSame : p.g a o = p.g o a := by
        rcases hclass o a b hoa hab with ⟨_, _, h10, _, _⟩ | ⟨h10, _, _, _⟩
        · exact h10
        · exact (hbase h10).elim
      have anchor (j : I) (hoj : o < j) :
          p.g o j = p.g o a ∧ p.g j o = p.g o a := by
        rcases lt_trichotomy a j with haj | heq | hja
        · rcases hclass o a j hoa haj with ⟨h02, _, _, h20, _⟩ | ⟨h10, _, _, _⟩
          · exact ⟨h02, h20⟩
          · exact (hbase h10).elim
        · subst j
          exact ⟨rfl, anchorSame⟩
        · rcases hclass o j a hoj hja with ⟨h02, _, h10, _, _⟩ | ⟨_, h20, _, _⟩
          · exact ⟨h02.symm, h10.trans h02.symm⟩
          · exact (hbase h20).elim
      refine Or.inl ⟨p.g o a, hf o a hoa, ?_⟩
      intro i j hij
      by_cases hi : i = o
      · subst i
        exact anchor j hij
      · have hoi := lt_of_le_of_ne (ho i) (Ne.symm hi)
        obtain ⟨hforward, hreverse⟩ := anchor i hoi
        rcases hclass o i j hoi hij with ⟨_, h12, _, _, h21⟩ | ⟨h10, _, _, _⟩
        · exact ⟨h12.trans hforward, h21.trans hforward⟩
        · exact (hf o a hoa (hreverse.symm.trans h10)).elim
  · intro h i j k hij hjk
    have hik := lt_trans hij hjk
    refine ((p.triangle i j k).diamond_iff_typeA (hf.triangle hij hjk) (hx i) (hx j) (hx k)).mpr ?_
    rcases h with ⟨g, _, hrates⟩ | ⟨u, _, hrates⟩
    · obtain ⟨h01, h10⟩ := hrates i j hij
      obtain ⟨h02, h20⟩ := hrates i k hik
      obtain ⟨h12, h21⟩ := hrates j k hjk
      exact Or.inl ⟨h02.trans h01.symm, h12.trans h01.symm,
        h10.trans h01.symm, h20.trans h01.symm, h21.trans h01.symm⟩
    · obtain ⟨h01, h10⟩ := hrates i j hij
      obtain ⟨h02, h20⟩ := hrates i k hik
      obtain ⟨h12, h21⟩ := hrates j k hjk
      refine Or.inr ⟨h10, h20, h21, ?_⟩
      change p.g i k = p.g i j + p.g j k
      linear_combination h02 - h01 - h12

end DiffusionAlgebras.Parameters
