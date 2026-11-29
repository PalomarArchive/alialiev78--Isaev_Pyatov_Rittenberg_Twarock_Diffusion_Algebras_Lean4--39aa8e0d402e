module

public import DiffusionAlgebras.Presentation
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The degenerate C presentation in §3 with both rates between the
inactive letters set to zero. The usual descending monomials do not span. -/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {K : Type*} [Field K]

private abbrev WordSpace (K : Type*) [Zero K] := Word 3 →₀ K

private def vacuumWeight (p : Parameters (Fin 3) K) : Word 3 → K
  | [] => 0
  | a :: w => (p.g a 0 * vacuumWeight p w - p.x 0) / p.g 0 a

private noncomputable def degenerateCOperator (p : Parameters (Fin 3) K) (i : Fin 3) :
    Module.End K (WordSpace K) :=
  Finsupp.lift (WordSpace K) K (Word 3)
    (fun w => if i = 0 then Finsupp.single w (vacuumWeight p w)
      else Finsupp.single (i :: w) 1)

private theorem degenerateCOperator_zero (p : Parameters (Fin 3) K) (w : Word 3) (c : K) :
    degenerateCOperator p 0 (Finsupp.single w c) = Finsupp.single w (c * vacuumWeight p w) := by
  simp [degenerateCOperator, Finsupp.smul_single, smul_eq_mul]

private theorem degenerateCOperator_inactive (p : Parameters (Fin 3) K) {i : Fin 3}
    (hi : i ≠ 0) (w : Word 3) (c : K) :
    degenerateCOperator p i (Finsupp.single w c) = Finsupp.single (i :: w) c := by
  simp [degenerateCOperator, hi, Finsupp.smul_single]

private theorem degenerateCOperator_mixed (p : Parameters (Fin 3) K) (i : Fin 3)
    (hi : i ≠ 0) (hx : p.x i = 0) (hg : p.g 0 i ≠ 0) :
    p.relationLeft (degenerateCOperator p) 0 i = p.relationRight (degenerateCOperator p) 0 i := by
  unfold relationLeft relationRight
  apply Finsupp.lhom_ext
  intro w c
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    degenerateCOperator_zero, degenerateCOperator_inactive p hi, Finsupp.smul_single, smul_eq_mul,
    hx, zero_mul, Finsupp.single_zero, zero_sub]
  have hweight : p.g 0 i * (c * vacuumWeight p (i :: w)) -
      p.g i 0 * (c * vacuumWeight p w) = -(p.x 0 * c) := by
    simp only [vacuumWeight]
    field_simp
    ring
  ext j
  by_cases hj : i :: w = j
  · subst j
    simpa using hweight
  · simp [Ne.symm hj]

private theorem degenerateCOperator_relations (p : Parameters (Fin 3) K)
    (hx1 : p.x 1 = 0) (hx2 : p.x 2 = 0) (h01 : p.g 0 1 ≠ 0) (h02 : p.g 0 2 ≠ 0)
    (h12 : p.g 1 2 = 0) (h21 : p.g 2 1 = 0) :
    p.SatisfiesRelations (degenerateCOperator p) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact ((by decide : ¬ _) hij).elim
    | exact degenerateCOperator_mixed p 1 (by decide) hx1 h01
    | exact degenerateCOperator_mixed p 2 (by decide) hx2 h02
    | change p.relationLeft (degenerateCOperator p) 1 2 = _
      simp [relationLeft, relationRight, h12, h21, hx1, hx2]

private def eraseZero (w : Word 3) : Word 3 :=
  w.filter (fun i => decide (i ≠ 0))

private theorem degenerateC_word_image (p : Parameters (Fin 3) K)
    (h : p.SatisfiesRelations (degenerateCOperator p)) (w : Word 3) :
    ∃ c : K, p.lift _ h (p.word w) (Finsupp.single [] 1) = Finsupp.single (eraseZero w) c := by
  induction w with
  | nil => exact ⟨1, by simp [eraseZero, Module.End.one_apply]⟩
  | cons a w ih =>
    obtain ⟨c, hc⟩ := ih
    rw [word_cons, map_mul, Module.End.mul_apply, lift_generator, hc]
    by_cases ha : a = 0
    · subst a
      exact ⟨c * vacuumWeight p (eraseZero w), by
        simpa [eraseZero] using degenerateCOperator_zero p (eraseZero w) c⟩
    · refine ⟨c, ?_⟩
      simpa only [eraseZero, List.filter_cons, decide_eq_true ha, ite_true] using
        degenerateCOperator_inactive p ha (eraseZero w) c

/-- If both rates between the two inactive generators vanish, the ascending
word `D₁D₂` is outside the linear span of the descending monomials. -/
theorem degenerateC_word_not_mem_orderedSpan (p : Parameters (Fin 3) K)
    (hx1 : p.x 1 = 0) (hx2 : p.x 2 = 0) (h01 : p.g 0 1 ≠ 0) (h02 : p.g 0 2 ≠ 0)
    (h12 : p.g 1 2 = 0) (h21 : p.g 2 1 = 0) :
    p.word [1, 2] ∉ Submodule.span K (Set.range p.orderedWord) := by
  let h := degenerateCOperator_relations p hx1 hx2 h01 h02 h12 h21
  let ρ := p.lift (degenerateCOperator p) h
  let coeff : p.Presented →ₗ[K] K :=
    { toFun := fun v => ρ v (Finsupp.single [] 1) [1, 2]
      map_add' := by simp
      map_smul' := by simp }
  have hz : Submodule.span K (Set.range p.orderedWord) ≤ LinearMap.ker coeff := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, hd⟩, rfl⟩
    change ρ (p.word w) (Finsupp.single [] 1) [1, 2] = 0
    obtain ⟨c, hc⟩ := degenerateC_word_image p h w
    change ρ (p.word w) (Finsupp.single [] 1) = Finsupp.single (eraseZero w) c at hc
    rw [hc]
    have hord : Descending (eraseZero w) := hd.filter _
    have hne : eraseZero w ≠ [1, 2] := fun he => by
      rw [he] at hord
      have h21 := (List.pairwise_cons.mp hord).1 2 (by simp)
      exact (by decide : ¬ (2 : Fin 3) ≤ 1) h21
    simp [Ne.symm hne]
  intro hspan
  have he := hz hspan
  change ρ (p.word [1, 2]) (Finsupp.single [] 1) [1, 2] = 0 at he
  have hcalc : ρ (p.word [1, 2]) (Finsupp.single [] 1) =
      Finsupp.single [1, 2] 1 := by
    simp only [word_cons, word_nil, map_mul, map_one, Module.End.mul_apply, Module.End.one_apply,
      ρ, lift_generator,
      degenerateCOperator_inactive p (show (1 : Fin 3) ≠ 0 by decide),
      degenerateCOperator_inactive p (show (2 : Fin 3) ≠ 0 by decide)]
  rw [hcalc, Finsupp.single_eq_same] at he
  exact one_ne_zero he

/-- The degenerate C presentation cannot have the standard PBW basis. -/
theorem degenerateC_orderedWords_not_span (p : Parameters (Fin 3) K)
    (hx1 : p.x 1 = 0) (hx2 : p.x 2 = 0) (h01 : p.g 0 1 ≠ 0) (h02 : p.g 0 2 ≠ 0)
    (h12 : p.g 1 2 = 0) (h21 : p.g 2 1 = 0) :
    Submodule.span K (Set.range p.orderedWord) ≠ ⊤ := by
  intro h
  apply p.degenerateC_word_not_mem_orderedSpan hx1 hx2 h01 h02 h12 h21
  rw [h]
  exact Submodule.mem_top

end DiffusionAlgebras.Parameters
