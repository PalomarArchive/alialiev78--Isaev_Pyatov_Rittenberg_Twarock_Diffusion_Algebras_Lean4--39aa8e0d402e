module

public import DiffusionAlgebras.FamiliesCD
public import DiffusionAlgebras.MatrixProductStates
import Mathlib.Tactic.Module

/-!
# Trace weights before and after the type C shift

After the shift in (3.17), the common nonzero rate difference makes
every cyclic trace vanish on the mixed sectors. The statement concerns
words containing both the shifted generator and inactive letters.
When the inactive rates are symmetric, (3.15) instead has nonzero
scalar trace weights on every word.
-/

@[expose] public section

namespace DiffusionAlgebras

section Vanishing

variable {I K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem qcomm_word (y : A) (D : I → A) (q : I → K)
    (hq : ∀ a, y * D a = q a • (D a * y)) (w : List I) :
    y * wordProduct D w = (w.map q).prod • (wordProduct D w * y) := by
  induction w with
  | nil => simp [wordProduct]
  | cons a w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
    calc
      _ = q a • (D a * (y * (w.map D).prod)) := by
        rw [← mul_assoc, hq a, smul_mul_assoc, mul_assoc]
      _ = _ := by rw [ih, mul_smul_comm, smul_smul, mul_assoc]

private theorem qcomm_pow {y z : A} {q : K} (hq : y * z = q • (z * y)) (m : ℕ) :
    y ^ m * z = q ^ m • (z * y ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ y, pow_succ q, mul_assoc, hq, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, mul_comm (q ^ m) q]

private theorem trace_eq_zero_of_qcomm {y z : A} {q : K} (trace : A →ₗ[K] K)
    (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (hq : y * z = q • (z * y)) (hne : q ≠ 1) : trace (y * z) = 0 := by
  have h := congrArg trace hq
  rw [map_smul, ← hcyc y z, smul_eq_mul] at h
  by_contra hn
  exact hne (mul_right_cancel₀ hn (h.symm.trans (one_mul _).symm))

private theorem qcomm_of_scale (g : I → K) (delta : K) (y : A) (D : I → A)
    (hg : ∀ a, g a ≠ 0) (hrel : ∀ a, g a • (y * D a) = (g a - delta) • (D a * y)) (a : I) :
    y * D a = ((g a - delta) / g a) • (D a * y) := by
  calc
    _ = (g a)⁻¹ • (g a • (y * D a)) := by
      rw [smul_smul, inv_mul_cancel₀ (hg a), one_smul]
    _ = _ := by rw [hrel a, smul_smul, mul_comm, ← div_eq_mul_inv]

private theorem qcomm_sort (y : A) (D : I → A) (q : I → K)
    (hq : ∀ a, y * D a = q a • (D a * y)) (w : List (Option I)) :
    ∃ c : K, wordProduct (fun a => a.elim y D) w =
      c • (wordProduct D (w.filterMap id) * y ^ (w.countP Option.isNone)) := by
  induction w with
  | nil => exact ⟨1, by simp [wordProduct]⟩
  | cons a w ih =>
    obtain ⟨c, hc⟩ := ih
    have prod_cons (a : Option I) : wordProduct (fun b => b.elim y D) (a :: w) =
        a.elim y D * wordProduct (fun b => b.elim y D) w := rfl
    cases a with
    | none =>
      refine ⟨c * ((w.filterMap id).map q).prod, ?_⟩
      rw [prod_cons, hc]
      simp only [Option.elim, List.filterMap_cons_none (f := id) rfl,
        List.countP_cons_of_pos (p := Option.isNone) (a := (none : Option I)) rfl]
      rw [mul_smul_comm, ← mul_assoc, qcomm_word y D q hq,
        smul_mul_assoc, smul_smul, mul_assoc, pow_succ']
    | some a =>
      refine ⟨c, ?_⟩
      rw [prod_cons, hc]
      simp only [Option.elim, List.filterMap_cons_some (f := id) rfl, List.countP_cons,
        Option.isNone_some, Bool.false_eq_true, ite_false, add_zero, mul_smul_comm,
        wordProduct, List.map_cons, List.prod_cons, mul_assoc]

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem list_prod_nonneg_lt_one (q : I → K) (hn : ∀ a, 0 ≤ q a)
    (hlt : ∀ a, q a < 1) (w : List I) :
    0 ≤ (w.map q).prod ∧ (w.map q).prod ≤ 1 ∧ (w ≠ [] → (w.map q).prod < 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    have h := (mul_le_of_le_one_right (hn a) ih.2.1).trans_lt (hlt a)
    exact ⟨mul_nonneg (hn a) ih.1, h.le, fun _ => h⟩

private theorem list_prod_gt_one (q : I → K) (hlt : ∀ a, 1 < q a) (w : List I) :
    1 ≤ (w.map q).prod ∧ (w ≠ [] → 1 < (w.map q).prod) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    have h := (hlt a).trans_le (le_mul_of_one_le_right (zero_le_one.trans (hlt a).le) ih.1)
    exact ⟨h.le, fun _ => h⟩

/-- If the parameters of (3.17) are nonnegative rates with a common nonzero
difference, the trace of a word with a nontrivial power of the shifted
generator followed by a nonempty inactive word vanishes.
The alphabet `I` indexes just the inactive letters. -/
theorem shiftedTypeC_mixed_trace_zero
    (g : I → K) (delta : K) (hdelta : delta ≠ 0) (hg : ∀ a, 0 < g a)
    (hr : ∀ a, 0 ≤ g a - delta) (y : A) (D : I → A)
    (hrel : ∀ a, g a • (y * D a) = (g a - delta) • (D a * y))
    (trace : A →ₗ[K] K) (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (m : ℕ) (hm : m ≠ 0) (w : List I) (hw : w ≠ []) :
    trace (y ^ m * wordProduct D w) = 0 := by
  let q a := (g a - delta) / g a
  have hq a : y * D a = q a • (D a * y) :=
    qcomm_of_scale g delta y D (fun i => (hg i).ne') hrel a
  apply trace_eq_zero_of_qcomm trace hcyc (qcomm_pow (qcomm_word y D q hq w) m)
  rcases lt_or_gt_of_ne hdelta with hneg | hpos
  · have hlt a : 1 < q a := by
      apply (lt_div_iff₀ (hg a)).mpr
      rw [one_mul]
      exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hneg)
    exact (one_lt_pow₀ ((list_prod_gt_one q hlt w).2 hw) hm).ne'
  · have hn a : 0 ≤ q a := div_nonneg (hr a) (hg a).le
    have hlt a : q a < 1 := by
      apply (div_lt_iff₀ (hg a)).mpr
      rw [one_mul]
      exact sub_lt_self _ hpos
    obtain ⟨hnw, _, hltw⟩ := list_prod_nonneg_lt_one q hn hlt w
    exact (pow_lt_one₀ hnw (hltw hw) hm).ne

/-- Every mixed word, including arbitrary interleavings of the shifted
generator and the inactive letters, has zero trace in (3.17). -/
theorem shiftedTypeC_mixed_sector_trace_zero
    (g : I → K) (delta : K) (hdelta : delta ≠ 0) (hg : ∀ a, 0 < g a)
    (hr : ∀ a, 0 ≤ g a - delta) (y : A) (D : I → A)
    (hrel : ∀ a, g a • (y * D a) = (g a - delta) • (D a * y))
    (trace : A →ₗ[K] K) (hcyc : ∀ u v, trace (u * v) = trace (v * u))
    (w : List (Option I)) (hy : none ∈ w) (hw : ∃ a, some a ∈ w) :
    trace (wordProduct (fun a => a.elim y D) w) = 0 := by
  let q a := (g a - delta) / g a
  have hq a : y * D a = q a • (D a * y) :=
    qcomm_of_scale g delta y D (fun i => (hg i).ne') hrel a
  have hcount : w.countP Option.isNone ≠ 0 :=
    (List.countP_pos_iff.mpr ⟨none, hy, rfl⟩).ne'
  have hinactive : w.filterMap id ≠ [] := by
    obtain ⟨a, ha⟩ := hw
    have hm : a ∈ w.filterMap id := List.mem_filterMap.mpr ⟨some a, ha, rfl⟩
    intro h
    exact List.not_mem_nil (h ▸ hm)
  obtain ⟨c, hc⟩ := qcomm_sort y D q hq w
  have hzero := shiftedTypeC_mixed_trace_zero g delta hdelta hg hr y D hrel trace hcyc
    (w.countP Option.isNone) hcount (w.filterMap id) hinactive
  rw [hc, map_smul, hcyc, hzero, smul_zero]

end Vanishing

section TypeC

variable {I K : Type*} [LinearOrder I] [Field K]

/-- A type C table of common nonzero offset and symmetric inactive rates
admits the scalar representation in the discussion after (3.17). -/
def typeCScalar (i : I) (xi delta : K) (a : I) : K :=
  if a = i then -xi / delta else 1

theorem typeCScalar_satisfiesRelations (i : I) (xi delta : K) (hdelta : delta ≠ 0)
    (mixedRate : I → K) (inactiveRate : I → I → K)
    (hsym : ∀ a b, a ≠ i → b ≠ i → inactiveRate a b = inactiveRate b a) :
    (cFamily i xi delta mixedRate inactiveRate).SatisfiesRelations (typeCScalar i xi delta) := by
  intro a b hab
  unfold Parameters.relationLeft Parameters.relationRight
  simp only [smul_eq_mul]
  rcases eq_or_ne a i with rfl | ha
  · have hb := hab.ne.symm
    simp [cFamily, cWithOffset, typeCScalar, hb]
    calc
      _ = delta * (-xi / delta) := by ring
      _ = -xi := by rw [mul_comm, div_mul_cancel₀ _ hdelta]
  · rcases eq_or_ne b i with rfl | hb
    · simp [cFamily, cWithOffset, typeCScalar, ha]
      calc
        _ = -delta * (-xi / delta) := by ring
        _ = xi := by rw [neg_mul, mul_comm, div_mul_cancel₀ _ hdelta, neg_neg]
    · simp [cFamily, cWithOffset, typeCScalar, ha, hb, hsym a b ha hb]

/-- For the unshifted algebra (3.15), the indicated scalar trace has a
nonzero value on every word when the source and offset are nonzero. -/
theorem typeC_exists_nonzero_cyclic_trace (i : I) (xi delta : K)
    (hxi : xi ≠ 0) (hdelta : delta ≠ 0) (mixedRate : I → K) (inactiveRate : I → I → K)
    (hsym : ∀ a b, a ≠ i → b ≠ i → inactiveRate a b = inactiveRate b a) :
    let p := cFamily i xi delta mixedRate inactiveRate
    ∃ trace : p.Presented →ₗ[K] K, (∀ u v, trace (u * v) = trace (v * u)) ∧
      (∀ a, trace (p.generator a) = typeCScalar i xi delta a) ∧
      ∀ w : List I, trace (wordProduct p.generator w) ≠ 0 := by
  let p := cFamily i xi delta mixedRate inactiveRate
  have hs : p.SatisfiesRelations (typeCScalar i xi delta) :=
    typeCScalar_satisfiesRelations i xi delta hdelta mixedRate inactiveRate hsym
  let character := p.lift (typeCScalar i xi delta) hs
  refine ⟨character.toLinearMap, ?_, p.lift_generator _ hs, ?_⟩
  · intro u v
    change character (u * v) = character (v * u)
    rw [map_mul, map_mul, mul_comm]
  · intro w
    change character (wordProduct p.generator w) ≠ 0
    induction w with
    | nil => simp [wordProduct]
    | cons a tail ih =>
      rw [show wordProduct p.generator (a :: tail) =
        p.generator a * wordProduct p.generator tail from rfl, map_mul]
      apply mul_ne_zero _ ih
      rw [show character (p.generator a) = typeCScalar i xi delta a from p.lift_generator _ hs a]
      by_cases ha : a = i
      · simp [typeCScalar, ha, hxi, hdelta]
      · simp [typeCScalar, ha]

end TypeC

end DiffusionAlgebras
