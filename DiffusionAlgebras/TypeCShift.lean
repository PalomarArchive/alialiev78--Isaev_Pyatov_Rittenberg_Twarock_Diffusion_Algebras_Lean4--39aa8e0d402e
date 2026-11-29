module

public import DiffusionAlgebras.Presentation
public import DiffusionAlgebras.FamiliesCD
public import DiffusionAlgebras.HomogeneousPBW
import Mathlib.Tactic.Module
import Mathlib.Algebra.Field.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Affine change of the active generator

The type C relations with a common nonzero mixed rate difference are
isomorphic to the homogeneous presentation. This generalizes (3.17)
to (4.6) of Isaev–Pyatov–Rittenberg and the affine change discussed
after (36) by Pyatov–Twarock.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

section Representations

variable {A : Type*} [Ring A] [Algebra K A]

/-- Add a scalar multiple of the unit to just the chosen generator. -/
def translateGenerator (i : I) (c : K) (d : I → A) (a : I) : A :=
  if a = i then d a + c • (1 : A) else d a

/-- The explicit change in the mixed quadratic side under an affine
translation. When the rate differences vary by block, so does the
change in the linear term. -/
theorem relationLeft_translateGenerator (p : Parameters I K)
    (i : I) (c : K) (d : I → A) {a : I} (ha : a ≠ i) :
    p.relationLeft (translateGenerator i c d) i a =
      p.relationLeft d i a + ((p.g i a - p.g a i) * c) • d a := by
  simp only [relationLeft, translateGenerator, ite_true, ite_eq_right ha, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- For a sole active source, the mixed relation at `a` after the
translation has source coefficient `p.x i - (p.g i a - p.g a i) * c`. -/
theorem mixed_relation_translateGenerator (p : Parameters I K)
    (i : I) (c : K) (d : I → A) (hd : p.SatisfiesRelations d)
    {a : I} (ha : a ≠ i) (hx : p.x a = 0) :
    p.relationLeft (translateGenerator i c d) i a =
      -(p.x i - (p.g i a - p.g a i) * c) • d a := by
  have h := (p.satisfiesRelations_iff_all d).mp hd i a
  rw [p.relationLeft_translateGenerator i c d ha, h]
  simp only [relationRight, hx, zero_smul]
  module

/-- Translating by `x_i / δ` eliminates the linear term at a nonzero
represented generator precisely when its own mixed rate difference equals
`δ`. In a blend this applies to every member of the selected block and to
any other block with the same offset. -/
theorem mixed_relation_div_eq_zero_iff (p : Parameters I K)
    (i : I) (δ : K) (hδ : δ ≠ 0) (hi : p.x i ≠ 0)
    (d : I → A) (hd : p.SatisfiesRelations d)
    {a : I} (ha : a ≠ i) (hx : p.x a = 0) (hne : d a ≠ 0) :
    p.relationLeft (translateGenerator i (p.x i / δ) d) i a = 0 ↔
      p.g i a - p.g a i = δ := by
  rw [p.mixed_relation_translateGenerator i (p.x i / δ) d hd ha hx]
  constructor
  · intro h
    have hzero : -(p.x i - (p.g i a - p.g a i) * (p.x i / δ)) = 0 := by
      by_contra hnonzero
      apply hne
      have eq := congrArg
        (fun z : A => (-(p.x i - (p.g i a - p.g a i) * (p.x i / δ)))⁻¹ • z) h
      simpa only [smul_smul, inv_mul_cancel₀ hnonzero, one_smul, smul_zero] using eq
    have hfactor :
        ((p.g i a - p.g a i) - δ) * (p.x i / δ) = 0 := by
      rw [sub_mul, mul_div_cancel₀ _ hδ, ← neg_sub]
      exact hzero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (div_ne_zero hi hδ))
  · intro h
    rw [h, mul_div_cancel₀ _ hδ, sub_self, neg_zero, zero_smul]

end Representations

/-- Retain the rates and change the source at `i` by `-δ * c`. -/
def translateSource (p : Parameters I K) (i : I) (δ c : K) : Parameters I K :=
  ⟨p.g, fun a => if a = i then p.x a - δ * c else p.x a⟩

theorem translateSource_inverse (p : Parameters I K) (i : I) (δ c : K) :
    (p.translateSource i δ c).translateSource i δ (-c) = p := by
  cases p with
  | mk g x =>
    simp only [translateSource, Parameters.mk.injEq, true_and]
    funext a
    by_cases ha : a = i <;> simp [ha]

theorem translateSource_satisfies (p : Parameters I K)
    (i : I) (δ c : K) (hx : ∀ a, a ≠ i → p.x a = 0)
    (hδ : ∀ a, a ≠ i → p.g i a - p.g a i = δ)
    {A : Type*} [Ring A] [Algebra K A] {d : I → A} (hd : p.SatisfiesRelations d) :
    (p.translateSource i δ c).SatisfiesRelations (translateGenerator i c d) := by
  let q := p.translateSource i δ c
  let e := translateGenerator i c d
  have hactive (a : I) (ha : a ≠ i) : q.relationLeft e i a = q.relationRight e i a := by
    have h := p.mixed_relation_translateGenerator i c d hd ha (hx a ha)
    rw [hδ a ha] at h
    simpa only [q, e, relationLeft, relationRight, translateSource, ite_eq_right ha, ite_true,
      translateGenerator, hx a ha, zero_smul, zero_sub, neg_smul] using h
  apply (q.satisfiesRelations_iff_all e).mpr
  intro a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b
      simp [relationLeft, relationRight]
    · exact hactive b hb
  · by_cases hb : b = i
    · subst b
      have h := congrArg (fun a : A => -a) (hactive a ha)
      simpa only [relationLeft, relationRight, neg_sub] using h
    · have h := (p.satisfiesRelations_iff_all d).mp hd a b
      simpa only [q, e, relationLeft, relationRight, translateSource, translateGenerator,
        ite_eq_right ha, ite_eq_right hb] using h

/-- Translating the distinguished generator by a scalar induces an
isomorphism of the exact presentations when the mixed rate difference
has one value. -/
def translateSourceEquiv (p : Parameters I K)
    (i : I) (δ c : K) (hx : ∀ a, a ≠ i → p.x a = 0)
    (hδ : ∀ a, a ≠ i → p.g i a - p.g a i = δ) :
    (p.translateSource i δ c).Presented ≃ₐ[K] p.Presented := by
  let q := p.translateSource i δ c
  have hqx : ∀ a, a ≠ i → q.x a = 0 := by
    intro a ha
    simpa only [q, translateSource, ite_eq_right ha] using hx a ha
  have hqδ : ∀ a, a ≠ i → q.g i a - q.g a i = δ := hδ
  let f := q.lift _ (p.translateSource_satisfies i δ c hx hδ p.satisfiesRelations_generator)
  have hb : p.SatisfiesRelations (translateGenerator i (-c) q.generator) := by
    have h := q.translateSource_satisfies i δ (-c) hqx hqδ q.satisfiesRelations_generator
    simpa only [q, translateSource_inverse] using h
  let b := p.lift _ hb
  refine AlgEquiv.ofAlgHom f b ?_ ?_
  · apply p.hom_ext
    intro a
    change f (b (p.generator a)) = p.generator a
    by_cases ha : a = i <;> simp [f, b, translateGenerator, ha, map_smul, map_one, add_assoc]
    module
  · apply q.hom_ext
    intro a
    change b (f (q.generator a)) = q.generator a
    by_cases ha : a = i <;> simp [f, b, translateGenerator, ha, map_smul, map_one, add_assoc]
    module

@[simp] theorem translateSourceEquiv_generator (p : Parameters I K) (i : I) (δ c : K)
    (hx : ∀ a, a ≠ i → p.x a = 0)
    (hδ : ∀ a, a ≠ i → p.g i a - p.g a i = δ) (a : I) :
    p.translateSourceEquiv i δ c hx hδ ((p.translateSource i δ c).generator a) =
      translateGenerator i c p.generator a :=
  (p.translateSource i δ c).lift_generator _
    (p.translateSource_satisfies i δ c hx hδ p.satisfiesRelations_generator) a

/-- The distinguished source vanishes after translating by its old
coefficient divided by the common nonzero rate difference. -/
theorem translateSource_div_eq_dFamily (p : Parameters I K) (i : I) (δ : K)
    (hδ : δ ≠ 0) (hx : ∀ a, a ≠ i → p.x a = 0) :
    p.translateSource i δ (p.x i / δ) = dFamily p.g := by
  apply eq_dFamily_of_zero_source
  intro a
  by_cases ha : a = i
  · subst a
    simp [translateSource, mul_div_cancel₀ _ hδ]
  · simp [translateSource, ha, hx a ha]

/-- The type C presentation, with a common nonzero offset, is isomorphic to
the type D presentation with the same rates. The new homogeneous generator
at `i` is the old one plus `x_i / δ` times the unit. -/
noncomputable def typeC_homogeneousEquiv (p : Parameters I K) (i : I) (δ : K)
    (hne : δ ≠ 0) (hx : ∀ a, a ≠ i → p.x a = 0)
    (hδ : ∀ a, a ≠ i → p.g i a - p.g a i = δ) :
    (dFamily p.g).Presented ≃ₐ[K] p.Presented := by
  rw [← p.translateSource_div_eq_dFamily i δ hne hx]
  exact p.translateSourceEquiv i δ (p.x i / δ) hx hδ

end DiffusionAlgebras.Parameters

namespace DiffusionAlgebras

variable {I K : Type*} [LinearOrder I] [Field K]

/-- Family C of (4.6), with a common nonzero offset, has an explicit
algebra equivalence to family D with exactly the same rates. -/
noncomputable def cFamily_homogeneousEquiv (i : I) (xi δ : K) (mixedRate : I → K)
    (inactiveRate : I → I → K) (hδ : δ ≠ 0) :
    (cFamily i xi δ mixedRate inactiveRate).Presented ≃ₐ[K]
      (dFamily (cFamily i xi δ mixedRate inactiveRate).g).Presented := by
  let p := cFamily i xi δ mixedRate inactiveRate
  have hx (a : I) (ha : a ≠ i) : p.x a = 0 := by
    simp [p, cFamily, cWithOffset, ha]
  have hd (a : I) (ha : a ≠ i) : p.g i a - p.g a i = δ := by
    simp [p, cFamily, cWithOffset, ha]
  exact (p.typeC_homogeneousEquiv i δ hδ hx hd).symm

end DiffusionAlgebras

namespace DiffusionAlgebras.Parameters

variable {n : Nat} {K : Type*} [Field K]

/-- The coefficient identities forced by writing translated homogeneous
generators in the original diffusion ansatz. -/
theorem homogeneous_translate_coefficients (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (c : Fin n → K)
    (h : p.SatisfiesRelations
      (fun i => (dFamily p.g).generator i + c i • (1 : (dFamily p.g).Presented)))
    {i j : Fin n} (hij : i < j) :
    p.x i = -((p.g i j - p.g j i) * c i) ∧
    p.x j = (p.g i j - p.g j i) * c j ∧
    (p.g i j - p.g j i) * c i * c j = 0 := by
  classical
  let q := dFamily p.g
  let d := q.generator
  let Λ := p.g i j - p.g j i
  have hbase : p.g i j • (d i * d j) - p.g j i • (d j * d i) = 0 := by
    have hs := q.satisfiesRelations_generator hij
    change p.g i j • (d i * d j) - p.g j i • (d j * d i) =
      (0 : K) • d i - (0 : K) • d j at hs
    exact hs.trans (by module)
  have hlinear :
      (Λ * c j) • d i + (Λ * c i) • d j + (Λ * c i * c j) • (1 : q.Presented) =
        p.x j • d i - p.x i • d j + (p.x j * c i - p.x i * c j) • (1 : q.Presented) := by
    have eq := h hij
    change p.relationLeft (fun a => d a + c a • (1 : q.Presented)) i j =
      p.relationRight (fun a => d a + c a • (1 : q.Presented)) i j at eq
    calc
      _ = p.relationLeft (fun a => d a + c a • (1 : q.Presented)) i j -
          (p.g i j • (d i * d j) - p.g j i • (d j * d i)) := by
        simp only [relationLeft, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
          mul_one, Λ]
        module
      _ = _ := by
        rw [eq, hbase, sub_zero]
        simp only [relationRight]
        module
  let B := q.homogeneousPBWBasis (fun a b hab => hf a b hab) (fun _ => rfl)
  let wi : {w : Word n // Descending w} := ⟨[i], by simp [Descending]⟩
  let wj : {w : Word n // Descending w} := ⟨[j], by simp [Descending]⟩
  let we : {w : Word n // Descending w} := ⟨[], by simp [Descending]⟩
  have bi : B wi = d i :=
    (q.homogeneousPBWBasis_apply (fun a b hab => hf a b hab) (fun _ => rfl) wi).trans
      (q.word_singleton i)
  have bj : B wj = d j :=
    (q.homogeneousPBWBasis_apply (fun a b hab => hf a b hab) (fun _ => rfl) wj).trans
      (q.word_singleton j)
  have be : B we = 1 :=
    (q.homogeneousPBWBasis_apply (fun a b hab => hf a b hab) (fun _ => rfl) we).trans
      q.word_nil
  have nij : wi ≠ wj := by simpa [wi, wj, Subtype.ext_iff] using hij.ne
  have nie : wi ≠ we := by simp [wi, we, Subtype.ext_iff]
  have nje : wj ≠ we := by simp [wj, we, Subtype.ext_iff]
  rw [← bi, ← bj, ← be] at hlinear
  have e₁ : Λ * c j = p.x j := by
    have e := congrArg (fun a => B.repr a wi) hlinear
    simpa [Finsupp.smul_apply, Module.Basis.repr_self_apply, nij.symm, nie.symm] using e
  have e₂ : Λ * c i = -p.x i := by
    have e := congrArg (fun a => B.repr a wj) hlinear
    simpa [Finsupp.smul_apply, Module.Basis.repr_self_apply, nij, nje.symm] using e
  have e₃ : Λ * c i * c j = p.x j * c i - p.x i * c j := by
    have e := congrArg (fun a => B.repr a we) hlinear
    simpa [Finsupp.smul_apply, Module.Basis.repr_self_apply, nie, nje] using e
  have hxi : p.x i = -(Λ * c i) := by rw [e₂, neg_neg]
  have hc : Λ * c i * c j = 0 := by
    rw [← e₁, hxi] at e₃
    linear_combination -e₃
  exact ⟨hxi, e₁.symm, hc⟩

/-- Any affine scalar translation of homogeneous generators that again
satisfies the diffusion ansatz has at most one nonzero source. -/
theorem homogeneous_translate_sources_unique (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (c : Fin n → K)
    (h : p.SatisfiesRelations
      (fun i => (dFamily p.g).generator i + c i • (1 : (dFamily p.g).Presented)))
    {i j : Fin n} (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) : i = j := by
  have forbid (a b : Fin n) (hab : a < b) (ha : p.x a ≠ 0) (hb : p.x b ≠ 0) : False := by
    obtain ⟨ea, eb, ec⟩ := p.homogeneous_translate_coefficients hf c h hab
    rw [ea, neg_ne_zero] at ha
    rw [eb] at hb
    exact (mul_ne_zero ha (by
      intro hzero
      exact hb (by rw [hzero, mul_zero]))) ec
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (forbid i j hij hi hj).elim
  · exact heq
  · exact (forbid j i hji hj hi).elim

/-- If a scalar translation from a type D presentation has a nonzero
source, its mixed rate differences have a common nonzero value.
This is the type C(1) rate pattern. -/
theorem homogeneous_translate_common_offset (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) (c : Fin n → K)
    (h : p.SatisfiesRelations
      (fun i => (dFamily p.g).generator i + c i • (1 : (dFamily p.g).Presented)))
    {i : Fin n} (hi : p.x i ≠ 0) (hother : ∃ j, j ≠ i) :
    (∀ a, a ≠ i → p.x a = 0) ∧
      ∃ δ : K, δ ≠ 0 ∧ ∀ a, a ≠ i → p.g i a - p.g a i = δ := by
  have eq (a : Fin n) (ha : a ≠ i) :
      p.x i = -((p.g i a - p.g a i) * c i) := by
    rcases lt_or_gt_of_ne ha with hat | hit
    · have e := (p.homogeneous_translate_coefficients hf c h hat).2.1
      linear_combination e
    · exact (p.homogeneous_translate_coefficients hf c h hit).1
  have hci : c i ≠ 0 := by
    obtain ⟨j, hj⟩ := hother
    intro hz
    apply hi
    simpa only [hz, mul_zero, neg_zero] using eq j hj
  refine ⟨fun a ha => ?_, -p.x i / c i, div_ne_zero (neg_ne_zero.mpr hi) hci, ?_⟩
  · by_contra hxa
    exact ha (p.homogeneous_translate_sources_unique hf c h hxa hi)
  · intro a ha
    apply (eq_div_iff hci).mpr
    linear_combination eq a ha

/-- With a nonzero source and at least two indices, the diffusion
presentation comes from an affine scalar translation of the homogeneous
generators with the same rates exactly in the type C(1) case with a
nonzero common offset. -/
theorem exists_homogeneous_translate_iff (p : Parameters (Fin n) K)
    (hf : p.ForwardNonzero) {i : Fin n} (hi : p.x i ≠ 0) (hother : ∃ j, j ≠ i) :
    (∃ c : Fin n → K, p.SatisfiesRelations
      (fun a => (dFamily p.g).generator a + c a • (1 : (dFamily p.g).Presented))) ↔
      (∀ a, a ≠ i → p.x a = 0) ∧
        ∃ δ : K, δ ≠ 0 ∧ ∀ a, a ≠ i → p.g i a - p.g a i = δ := by
  constructor
  · rintro ⟨c, h⟩
    exact p.homogeneous_translate_common_offset hf c h hi hother
  · rintro ⟨hx, δ, hδ, hmixed⟩
    let c := p.x i / δ
    let q := dFamily p.g
    have hq : p.translateSource i δ c = q := p.translateSource_div_eq_dFamily i δ hδ hx
    have hinv : q.translateSource i δ (-c) = p := by
      rw [← hq, translateSource_inverse]
    have hd := q.translateSource_satisfies i δ (-c) (fun _ _ => rfl)
      hmixed q.satisfiesRelations_generator
    rw [hinv] at hd
    refine ⟨fun a => if a = i then -c else 0, ?_⟩
    have heq :
        (fun a => q.generator a + (if a = i then -c else 0) • (1 : q.Presented)) =
          translateGenerator i (-c) q.generator := by
      funext a
      by_cases ha : a = i <;> simp [translateGenerator, ha]
      have hz : (0 : K) • (1 : q.Presented) = 0 := zero_smul K (1 : q.Presented)
      rw [hz]
    change p.SatisfiesRelations (fun a => q.generator a + (if a = i then -c else 0) • (1 : q.Presented))
    rwa [heq]

end DiffusionAlgebras.Parameters
