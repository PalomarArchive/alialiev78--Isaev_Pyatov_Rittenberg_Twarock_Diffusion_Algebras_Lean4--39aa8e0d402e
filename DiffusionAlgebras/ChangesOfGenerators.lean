module

public import DiffusionAlgebras.Presentation
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Order.Hom.Basic
import Mathlib.Algebra.Field.Basic

/-!
# Rescaling and relabeling the generators

Rescaling, relabeling and mirror reflection are discussed after
Theorem 3.5 of Pyatov–Twarock, Construction of Diffusion Algebras.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

section Rescaling

variable {I K : Type*} [LT I] [CommRing K]

/-- Replacing each generator by `κ i` times itself multiplies its source
by the same factor and leaves the rates fixed. -/
def rescale (p : Parameters I K) (κ : I → Kˣ) : Parameters I K :=
  ⟨p.g, fun i => (κ i : K) * p.x i⟩

theorem rescale_satisfies (p : Parameters I K) (κ : I → Kˣ)
    {A : Type*} [Ring A] [Algebra K A] {d : I → A} (h : p.SatisfiesRelations d) :
    (p.rescale κ).SatisfiesRelations (fun i => (κ i : K) • d i) := by
  intro i j hij
  have scaled := congrArg (fun a : A => ((κ i : K) * (κ j : K)) • a) (h hij)
  simp only [relationLeft, relationRight, rescale, smul_sub, smul_smul,
    smul_mul_assoc, mul_smul_comm] at scaled ⊢
  simpa only [mul_assoc, mul_left_comm, mul_comm] using scaled

omit [LT I] in
@[simp] theorem rescale_inverse (p : Parameters I K) (κ : I → Kˣ) :
    (p.rescale κ).rescale (fun i => (κ i)⁻¹) = p := by
  cases p
  simp only [rescale, Parameters.mk.injEq, true_and]
  funext i
  simp [← mul_assoc, ← Units.val_mul]

/-- Unit rescalings induce algebra isomorphisms of the presentations. -/
def rescaleEquiv (p : Parameters I K) (κ : I → Kˣ) :
    (p.rescale κ).Presented ≃ₐ[K] p.Presented := by
  let forward := (p.rescale κ).lift (fun i => (κ i : K) • p.generator i)
    (p.rescale_satisfies κ p.satisfiesRelations_generator)
  have inverseRel : p.SatisfiesRelations
      (fun i => (↑((κ i)⁻¹) : K) • (p.rescale κ).generator i) := by
    simpa only [rescale_inverse] using
      (p.rescale κ).rescale_satisfies (fun i => (κ i)⁻¹)
        (p.rescale κ).satisfiesRelations_generator
  let backward := p.lift _ inverseRel
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply p.hom_ext
    intro i
    simp [forward, backward, smul_smul, ← Units.val_mul]
  · apply (p.rescale κ).hom_ext
    intro i
    simp [forward, backward, smul_smul, ← Units.val_mul]

@[simp] theorem rescaleEquiv_generator (p : Parameters I K) (κ : I → Kˣ) (i : I) :
    p.rescaleEquiv κ ((p.rescale κ).generator i) = (κ i : K) • p.generator i := by
  exact (p.rescale κ).lift_generator _ (p.rescale_satisfies κ p.satisfiesRelations_generator) i

@[simp] theorem rescale_forwardNonzero_iff (p : Parameters I K) (κ : I → Kˣ) :
    (p.rescale κ).ForwardNonzero ↔ p.ForwardNonzero := Iff.rfl

end Rescaling

section Field

variable {I K : Type*} [LT I] [Field K]

@[simp] theorem rescale_diamond_iff (p : Parameters I K) (κ : I → Kˣ) :
    (p.rescale κ).Diamond ↔ p.Diamond := by
  simp [Diamond, triangle, Triangle.Diamond, Triangle.lambda01, Triangle.lambda02,
    Triangle.lambda12, rescale, mul_eq_zero, Units.ne_zero]

/-- A unit scaling that prescribes the values of all nonzero sources. -/
noncomputable def sourceScale (p : Parameters I K) (target : I → Kˣ) (i : I) : Kˣ := by
  classical
  exact if h : p.x i = 0 then 1 else target i * (Units.mk0 (p.x i) h)⁻¹

omit [LT I] in
theorem sourceScale_x_of_ne_zero (p : Parameters I K) (target : I → Kˣ) (i : I)
    (hi : p.x i ≠ 0) : (p.rescale (p.sourceScale target)).x i = ↑(target i) := by
  classical
  simp [rescale, sourceScale, hi]

omit [LT I] in
@[simp] theorem rescale_x_eq_zero_iff (p : Parameters I K) (κ : I → Kˣ) (i : I) :
    (p.rescale κ).x i = 0 ↔ p.x i = 0 := by
  simp [rescale, Units.ne_zero]

/-- Divide every relation by the same nonzero coefficient. -/
private theorem constant_rate_source_satisfies_iff (r : K) (hr : r ≠ 0)
    {A : Type*} [Ring A] [Algebra K A] (d : I → A) :
    (Parameters.mk (fun _ _ => r) (fun _ => r)).SatisfiesRelations d ↔
      (Parameters.mk (fun _ _ => (1 : K)) (fun _ => 1)).SatisfiesRelations d := by
  constructor <;> intro h i j hij
  · have eq := congrArg (fun a : A => r⁻¹ • a) (h hij)
    simpa only [relationLeft, relationRight, smul_sub, smul_smul, inv_mul_cancel₀ hr,
      one_smul] using eq
  · have eq := congrArg (fun a : A => r • a) (h hij)
    simpa only [relationLeft, relationRight, one_smul, smul_sub] using eq

/-- The pure A(I) rescaling after (3.5) gives the parameter-free presentation
with relations `[E_i,E_j] = E_i − E_j`. -/
@[no_expose]
noncomputable def constantRateAINormalization (r : K) (hr : r ≠ 0) (x : I → K)
    (hx : ∀ i, x i ≠ 0) :
    (Parameters.mk (fun _ _ : I => (1 : K)) (fun _ => 1)).Presented ≃ₐ[K]
      (Parameters.mk (fun _ _ => r) x).Presented := by
  let p : Parameters I K := ⟨fun _ _ => r, x⟩
  let q : Parameters I K := ⟨fun _ _ => 1, fun _ => 1⟩
  let c : Parameters I K := ⟨fun _ _ => r, fun _ => r⟩
  let κ := p.sourceScale (fun _ => Units.mk0 r hr)
  have hc : p.rescale κ = c := by
    unfold rescale
    congr 1
    funext i
    exact sourceScale_x_of_ne_zero p (fun _ => Units.mk0 r hr) i (hx i)
  let forward := q.lift c.generator <|
    (constant_rate_source_satisfies_iff r hr c.generator).mp c.satisfiesRelations_generator
  let backward := c.lift q.generator <|
    (constant_rate_source_satisfies_iff r hr q.generator).mpr q.satisfiesRelations_generator
  let scale : q.Presented ≃ₐ[K] c.Presented := by
    refine AlgEquiv.ofAlgHom forward backward ?_ ?_
    · apply c.hom_ext
      intro i
      simp [forward, backward]
    · apply q.hom_ext
      intro i
      simp [forward, backward]
  exact scale.trans (hc ▸ p.rescaleEquiv κ)

end Field

section Relabeling

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [CommRing K]

/-- Pull a rate table back by a bijection of its labels. -/
def relabel (p : Parameters I K) (e : J ≃ I) : Parameters J K :=
  ⟨fun i j => p.g (e i) (e j), fun i => p.x (e i)⟩

/-- The equations over all pairs are invariant under arbitrary permutations. -/
def relabelEquiv (p : Parameters I K) (e : J ≃ I) :
    (p.relabel e).Presented ≃ₐ[K] p.Presented := by
  let q := p.relabel e
  have forwardRel : q.SatisfiesRelations (fun j => p.generator (e j)) := by
    intro a b _
    exact (p.satisfiesRelations_iff_all p.generator).mp p.satisfiesRelations_generator (e a) (e b)
  have backwardRel : p.SatisfiesRelations (fun i => q.generator (e.symm i)) := by
    intro a b _
    have h := (q.satisfiesRelations_iff_all q.generator).mp q.satisfiesRelations_generator
      (e.symm a) (e.symm b)
    simpa only [q, relabel, relationLeft, relationRight, Equiv.apply_symm_apply] using h
  let forward := q.lift _ forwardRel
  let backward := p.lift _ backwardRel
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply p.hom_ext
    intro i
    simp [forward, backward]
  · apply q.hom_ext
    intro i
    simp [forward, backward, q]

@[simp] theorem relabelEquiv_generator (p : Parameters I K) (e : J ≃ I) (j : J) :
    p.relabelEquiv e ((p.relabel e).generator j) = p.generator (e j) := by
  refine (p.relabel e).lift_generator (fun j => p.generator (e j)) ?_ j
  intro a b _
  exact (p.satisfiesRelations_iff_all p.generator).mp p.satisfiesRelations_generator (e a) (e b)

/-- With nonzero original forward rates, only the inversions of a relabeling
need to be checked for the new forward-rate requirement. -/
theorem relabel_forwardNonzero_iff_inversions (p : Parameters I K) (hp : p.ForwardNonzero)
    (e : J ≃ I) :
    (p.relabel e).ForwardNonzero ↔
      ∀ a b, a < b → e b < e a → p.g (e a) (e b) ≠ 0 := by
  refine ⟨fun h a b hab _ => h a b hab, ?_⟩
  intro h a b hab
  rcases lt_or_gt_of_ne (fun eq => hab.ne (e.injective eq)) with he | he
  · exact hp _ _ he
  · exact h a b hab he

@[simp] theorem relabel_orderIso_forwardNonzero_iff (p : Parameters I K) (e : J ≃o I) :
    (p.relabel e.toEquiv).ForwardNonzero ↔ p.ForwardNonzero := by
  constructor
  · intro h a b hab
    simpa only [relabel, Equiv.apply_symm_apply] using
      h (e.toEquiv.symm a) (e.toEquiv.symm b) (e.symm.strictMono hab)
  · intro h a b hab
    exact h (e a) (e b) (e.strictMono hab)

@[simp] theorem relabel_orderIso_diamond_iff (p : Parameters I K) (e : J ≃o I) :
    (p.relabel e.toEquiv).Diamond ↔ p.Diamond := by
  constructor
  · intro h a b c hab hbc
    simpa only [relabel, triangle, Equiv.apply_symm_apply] using
      h (e.toEquiv.symm a) (e.toEquiv.symm b) (e.toEquiv.symm c)
        (e.symm.strictMono hab) (e.symm.strictMono hbc)
  · intro h a b c hab hbc
    exact h (e a) (e b) (e c) (e.strictMono hab) (e.strictMono hbc)

end Relabeling

section Mirror

open OrderDual MulOpposite

variable {I K : Type*} [LT I] [CommRing K]

/-- Reverse the order and the multiplication. The two rate slots are
interchanged, and the sources acquire a common minus sign. -/
def mirror (p : Parameters I K) : Parameters Iᵒᵈ K :=
  ⟨fun a b => p.g (ofDual b) (ofDual a), fun a => -p.x (ofDual a)⟩

theorem mirror_satisfies (p : Parameters I K) {A : Type*} [Ring A] [Algebra K A]
    {d : I → A} (h : p.SatisfiesRelations d) :
    p.mirror.SatisfiesRelations (fun i => op (d (ofDual i))) := by
  intro a b hab
  apply MulOpposite.unop_injective
  simpa only [relationLeft, relationRight, mirror, unop_sub, unop_smul, unop_mul,
    unop_op, neg_smul, unop_neg, sub_neg_eq_add, neg_add_eq_sub] using h (show ofDual b < ofDual a from hab)

theorem satisfies_mirror (p : Parameters I K) {A : Type*} [Ring A] [Algebra K A]
    {d : Iᵒᵈ → A} (h : p.mirror.SatisfiesRelations d) :
    p.SatisfiesRelations (fun i => op (d (toDual i))) := by
  intro a b hab
  apply MulOpposite.unop_injective
  have he := h (show toDual b < toDual a from hab)
  simpa only [relationLeft, relationRight, mirror, unop_sub, unop_smul, unop_mul,
    unop_op, ofDual_toDual, neg_smul, sub_neg_eq_add, neg_add_eq_sub] using he

/-- Mirror reflection identifies the reversed presentation with the
multiplicative opposite of the original algebra. -/
def mirrorEquiv (p : Parameters I K) : p.mirror.Presented ≃ₐ[K] p.Presentedᵐᵒᵖ := by
  let forward := p.mirror.lift (fun i => op (p.generator (ofDual i)))
    (p.mirror_satisfies p.satisfiesRelations_generator)
  let reverse := p.lift (fun i => op (p.mirror.generator (toDual i)))
    (p.satisfies_mirror p.mirror.satisfiesRelations_generator)
  let backward := AlgHom.opComm reverse
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply AlgHom.unop.injective
    apply p.hom_ext
    intro i
    change unop (forward (unop (reverse (p.generator i)))) = p.generator i
    simp [forward, reverse]
  · apply p.mirror.hom_ext
    intro i
    change unop (reverse (unop (forward (p.mirror.generator i)))) = p.mirror.generator i
    simp [forward, reverse]

@[simp] theorem mirrorEquiv_generator (p : Parameters I K) (i : Iᵒᵈ) :
    p.mirrorEquiv (p.mirror.generator i) = op (p.generator (ofDual i)) :=
  p.mirror.lift_generator _ (p.mirror_satisfies p.satisfiesRelations_generator) i

@[simp] theorem mirror_forwardNonzero_iff (p : Parameters I K) :
    p.mirror.ForwardNonzero ↔ p.ForwardNonzero :=
  ⟨fun h a b hab => h (toDual b) (toDual a) hab, fun h a b hab => h (ofDual b) (ofDual a) hab⟩

end Mirror

end DiffusionAlgebras.Parameters
