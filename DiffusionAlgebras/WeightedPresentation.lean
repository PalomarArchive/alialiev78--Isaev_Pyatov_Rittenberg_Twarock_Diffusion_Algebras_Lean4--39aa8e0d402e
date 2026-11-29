module

public import DiffusionAlgebras.Presentation
public import DiffusionAlgebras.SquareDisjointContext
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Quotient presentations of finite weighted rewrites

The monoid algebra on the free monoid is a free associative algebra. Impose
one oriented polynomial equation per ascending pair. A compatible normal
form descends to the actual quotient, and termination gives spanning.
-/

@[expose] public section

namespace DiffusionAlgebras.WeightedSupport

variable {n : Nat} {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M]

/-- Compatibility with one rewrite in any left and right contexts. -/
def RespectsRewrites (rules : Rules n K) (value : Word n → M) : Prop :=
  ∀ (u v : Word n) (a b : Fin n), a < b →
    value (u ++ a :: b :: v) = (rules a b).eval (fun w => value (u ++ w ++ v))

abbrev WordAlgebra (n : Nat) (K : Type*) [Field K] :=
  MonoidAlgebra K (FreeMonoid (Fin n))

noncomputable def freeWord (w : Word n) : WordAlgebra n K :=
  MonoidAlgebra.of K _ (FreeMonoid.ofList w)

private theorem freeWord_append (u v : Word n) :
    freeWord (K := K) (u ++ v) = freeWord u * freeWord v := by
  rw [freeWord, FreeMonoid.ofList_append, map_mul]
  rfl

inductive DefiningRelation (rules : Rules n K) : WordAlgebra n K → WordAlgebra n K → Prop where
  | pair (a b : Fin n) (hab : a < b) :
      DefiningRelation rules (freeWord [a, b]) ((rules a b).eval freeWord)

noncomputable def congruence (rules : Rules n K) : RingCon (WordAlgebra n K) :=
  ringConGen (DefiningRelation rules)

abbrev Presented (rules : Rules n K) := (congruence rules).Quotient

noncomputable def quotientHom (rules : Rules n K) : WordAlgebra n K →ₐ[K] Presented rules :=
  (congruence rules).mkₐ K

noncomputable def word (rules : Rules n K) (w : Word n) : Presented rules :=
  quotientHom rules (freeWord w)

noncomputable def generator (rules : Rules n K) (a : Fin n) : Presented rules :=
  word rules [a]

noncomputable def orderedWord (rules : Rules n K) (w : {w : Word n // Descending w}) : Presented rules :=
  word rules w.val

theorem word_append (rules : Rules n K) (u v : Word n) :
    word rules (u ++ v) = word rules u * word rules v := by
  rw [word, freeWord_append, map_mul]
  rfl

private theorem eval_comp_linearMap {ι : Type*} {N : Type*}
    [AddCommGroup N] [Module K N] (terms : WeightedSupport ι K)
    (f : M →ₗ[K] N) (value : List ι → M) :
    f (terms.eval value) = terms.eval (fun w => f (value w)) := by
  induction terms with
  | nil => exact map_zero f
  | cons t ts ih =>
    change f (t.2 • value t.1 + eval ts value) =
      t.2 • f (value t.1) + eval ts (fun w => f (value w))
    rw [map_add, map_smul, ih]

private noncomputable def contextualize (u v : WordAlgebra n K) : WordAlgebra n K →ₗ[K] WordAlgebra n K where
  toFun x := u * x * v
  map_add' a b := by simp [mul_add, add_mul]
  map_smul' r a := by simp

private theorem contextualize_freeWord (u v w : Word n) :
    contextualize (freeWord (K := K) u) (freeWord v) (freeWord w) = freeWord (u ++ w ++ v) := by
  rw [freeWord_append, freeWord_append]
  rfl

theorem word_respectsRewrites (rules : Rules n K) : RespectsRewrites rules (word rules) := by
  intro u v a b hab
  have hr : congruence rules (freeWord [a, b]) ((rules a b).eval freeWord) :=
    RingConGen.Rel.of _ _ (.pair a b hab)
  have hc := (congruence rules).mul ((congruence rules).mul
    ((congruence rules).refl (freeWord u)) hr) ((congruence rules).refl (freeWord v))
  have he : quotientHom rules (freeWord u * freeWord [a, b] * freeWord v) =
      quotientHom rules (freeWord u * (rules a b).eval freeWord * freeWord v) :=
    Quotient.sound hc
  change quotientHom rules (contextualize (freeWord u) (freeWord v) (freeWord [a, b])) =
    ((quotientHom rules).toLinearMap ∘ₗ contextualize (freeWord u) (freeWord v))
      ((rules a b).eval freeWord) at he
  rw [eval_comp_linearMap] at he
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, contextualize_freeWord,
    List.append_assoc, List.cons_append, List.nil_append, word] using he

/-- The generators satisfy the polynomial equation at every ascending pair. -/
theorem generator_pair_relation (rules : Rules n K) {a b : Fin n} (hab : a < b) :
    generator rules a * generator rules b = (rules a b).eval (word rules) := by
  have h := word_respectsRewrites rules [] [] a b hab
  unfold generator
  rw [← word_append rules [a] [b]]
  simpa only [List.cons_append, List.nil_append, List.append_nil] using h

section UniversalProperty

variable {A : Type*} [Ring A] [Algebra K A]

/-- The polynomial equations for specified generator images. -/
def SatisfiesRules (rules : Rules n K) (d : Fin n → A) : Prop :=
  ∀ a b, a < b → d a * d b = (rules a b).eval (fun w => (w.map d).prod)

theorem word_eq_prod_generators (rules : Rules n K) (w : Word n) :
    word rules w = (w.map (generator rules)).prod := by
  induction w with
  | nil => simp [word, freeWord, ← MonoidAlgebra.one_def]
  | cons a w ih =>
    change word rules ([a] ++ w) = generator rules a * (w.map (generator rules)).prod
    rw [word_append, ih]
    rfl

theorem satisfiesRules_generator (rules : Rules n K) : SatisfiesRules rules (generator rules) := by
  intro a b hab
  simpa only [← word_eq_prod_generators] using generator_pair_relation rules hab

private noncomputable def liftFree (d : Fin n → A) : WordAlgebra n K →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid (Fin n)) (FreeMonoid.lift d)

private theorem liftFree_word (d : Fin n → A) (w : Word n) :
    liftFree (K := K) d (freeWord w) = (w.map d).prod := by
  rw [liftFree, freeWord, MonoidAlgebra.lift_of, FreeMonoid.lift_ofList]

/-- A solution of the equations extends to an algebra homomorphism. -/
@[no_expose]
noncomputable def lift (rules : Rules n K) (d : Fin n → A) (hd : SatisfiesRules rules d) :
    Presented rules →ₐ[K] A :=
  (congruence rules).liftₐ (liftFree d) <| by
    rw [congruence, RingCon.ringConGen_le]
    intro lhs rhs h
    obtain ⟨a, b, hab⟩ := h
    rw [RingCon.ker_apply]
    change liftFree (K := K) d (freeWord [a, b]) =
      (liftFree (K := K) d).toLinearMap ((rules a b).eval freeWord)
    rw [eval_comp_linearMap]
    simpa only [AlgHom.toLinearMap_apply, liftFree_word, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using hd a b hab

@[simp] theorem lift_generator (rules : Rules n K) (d : Fin n → A)
    (hd : SatisfiesRules rules d) (i : Fin n) : lift rules d hd (generator rules i) = d i := by
  change liftFree (K := K) d (freeWord [i]) = d i
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    liftFree_word (K := K) d [i]

/-- Algebra maps out of the quotient are determined by the generator images. -/
theorem hom_ext (rules : Rules n K) {f g : Presented rules →ₐ[K] A}
    (h : ∀ a, f (generator rules a) = g (generator rules a)) : f = g := by
  apply RingCon.Quotient.hom_extₐ
  apply (MonoidAlgebra.lift K A (FreeMonoid (Fin n))).symm.injective
  apply FreeMonoid.hom_eq
  exact h

/-- The universal property of the weighted presentation. -/
noncomputable def representationEquiv (rules : Rules n K) :
    (Presented rules →ₐ[K] A) ≃ {d : Fin n → A // SatisfiesRules rules d} where
  toFun f := ⟨f ∘ generator rules, by
    intro a b hab
    have eq := congrArg f (generator_pair_relation rules hab)
    change f (generator rules a * generator rules b) = (f.toLinearMap) ((rules a b).eval (word rules)) at eq
    rw [map_mul, eval_comp_linearMap] at eq
    simpa only [AlgHom.toLinearMap_apply, word_eq_prod_generators, Function.comp_apply,
      map_list_prod, List.map_map] using eq⟩
  invFun d := lift rules d.1 d.2
  left_inv f := hom_ext rules fun i => lift_generator rules (f ∘ generator rules) _ i
  right_inv d := Subtype.ext (funext (lift_generator rules d.1 d.2))

end UniversalProperty

private noncomputable def evalFree (value : Word n → M) : WordAlgebra n K →ₗ[K] M :=
  Finsupp.linearCombination K (value ∘ FreeMonoid.toList) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

private theorem evalFree_word (value : Word n → M) (w : Word n) :
    evalFree (K := K) value (freeWord w) = value w := by
  change Finsupp.linearCombination K (value ∘ FreeMonoid.toList)
    (Finsupp.single (FreeMonoid.ofList w) 1) = value w
  simp

private def contextCongruence (N : WordAlgebra n K →ₗ[K] M) : RingCon (WordAlgebra n K) where
  r a b := ∀ u v, N (u * a * v) = N (u * b * v)
  iseqv :=
    ⟨fun _ _ _ => rfl, fun h u v => (h u v).symm, fun h h' u v => (h u v).trans (h' u v)⟩
  add' := by
    intro a b c d hab hcd u v
    simp only [mul_add, add_mul, map_add, hab u v, hcd u v]
  mul' := by
    intro a b c d hab hcd u v
    have right : N (u * b * (c * v)) = N (u * b * (d * v)) := by
      simpa only [mul_assoc] using hcd (u * b) v
    simpa only [mul_assoc] using (hab u (c * v)).trans right

private theorem evalFree_relation_word (rules : Rules n K) (value : Word n → M)
    (hv : RespectsRewrites rules value) (u v : Word n) (a b : Fin n) (hab : a < b) :
    evalFree (K := K) value (freeWord u * freeWord [a, b] * freeWord v) =
      evalFree (K := K) value (freeWord u * (rules a b).eval freeWord * freeWord v) := by
  change evalFree (K := K) value (contextualize (freeWord u) (freeWord v) (freeWord [a, b])) =
    (evalFree (K := K) value ∘ₗ contextualize (freeWord u) (freeWord v)) ((rules a b).eval freeWord)
  rw [eval_comp_linearMap]
  simpa only [LinearMap.comp_apply, contextualize_freeWord, evalFree_word,
    List.append_assoc, List.cons_append, List.nil_append] using hv u v a b hab

private theorem evalFree_relation (rules : Rules n K) (value : Word n → M)
    (hv : RespectsRewrites rules value) (a b : Fin n) (hab : a < b) :
    contextCongruence (evalFree (K := K) value) (freeWord [a, b]) ((rules a b).eval freeWord) := by
  intro u v
  induction u using MonoidAlgebra.induction_on generalizing v with
  | of u =>
    induction v using MonoidAlgebra.induction_on with
    | of v =>
      simpa only [freeWord, FreeMonoid.ofList_toList] using
        evalFree_relation_word rules value hv u.toList v.toList a b hab
    | add a' b' ha hb => simp only [mul_add, map_add, ha, hb]
    | smul r a' ha => simp only [mul_smul_comm, map_smul, ha]
  | add a' b' ha hb => simp only [add_mul, map_add, ha v, hb v]
  | smul r a' ha => simp only [smul_mul_assoc, map_smul, ha v]

/-- A compatible word evaluation gives a linear map on the quotient. -/
@[no_expose]
noncomputable def liftEvaluation (rules : Rules n K) (value : Word n → M)
    (hv : RespectsRewrites rules value) : Presented rules →ₗ[K] M where
  toFun := Quotient.lift (evalFree (K := K) value) fun a b h => by
    have hle : congruence rules ≤ contextCongruence (evalFree (K := K) value) := by
      rw [congruence, RingCon.ringConGen_le]
      intro a b h
      obtain ⟨a, b, hab⟩ := h
      exact evalFree_relation rules value hv a b hab
    simpa only [one_mul, mul_one] using (hle h) 1 1
  map_add' := by
    intro a b
    obtain ⟨u, rfl⟩ := (congruence rules).mkₐ_surjective (α := K) a
    obtain ⟨v, rfl⟩ := (congruence rules).mkₐ_surjective (α := K) b
    rw [← map_add ((congruence rules).mkₐ K)]
    exact map_add (evalFree (K := K) value) u v
  map_smul' := by
    intro c a
    obtain ⟨u, rfl⟩ := (congruence rules).mkₐ_surjective (α := K) a
    rw [← map_smul ((congruence rules).mkₐ K)]
    exact map_smul (evalFree (K := K) value) c u

@[simp]
theorem liftEvaluation_word (rules : Rules n K) (value : Word n → M)
    (hv : RespectsRewrites rules value) (w : Word n) :
    liftEvaluation rules value hv (word rules w) = value w :=
  evalFree_word value w

theorem orderedWords_linearIndependent_of_evaluation (rules : Rules n K)
    (value : Word n → ({w : Word n // Descending w} →₀ K))
    (hv : RespectsRewrites rules value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.val = Finsupp.single w 1) :
    LinearIndependent K (orderedWord rules) := by
  apply LinearIndependent.of_comp (liftEvaluation rules value hv)
  have heq : (liftEvaluation rules value hv : Presented rules → _) ∘ orderedWord rules =
      fun w => Finsupp.single w 1 := by
    funext w
    change liftEvaluation rules value hv (word rules w.val) = _
    rw [liftEvaluation_word, hordered]
  rw [heq]
  exact Finsupp.linearIndependent_single_one K {w : Word n // Descending w}

private theorem eval_mem_submodule {ι : Type*} (S : Submodule K M)
    (support : WeightedSupport ι K) (f : List ι → M) (h : ∀ t ∈ support, f t.1 ∈ S) :
    support.eval f ∈ S := by
  induction support with
  | nil => exact S.zero_mem
  | cons t ts ih =>
    exact S.add_mem (S.smul_mem t.2 (h _ List.mem_cons_self))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Decreasing words span the presented algebra under any decreasing weight. -/
theorem orderedWords_span_top (rules : Rules n K) (weight : Word n → Nat)
    (hdec : ∀ (u v : Word n) (a b : Fin n), a < b → ∀ t ∈ rules a b,
      weight (u ++ t.1 ++ v) < weight (u ++ a :: b :: v)) :
    Submodule.span K (Set.range (orderedWord rules)) = ⊤ := by
  let S := Submodule.span K (Set.range (orderedWord rules))
  have hw (w : Word n) : word rules w ∈ S := by
    induction w using (measure weight).wf.induction with
    | h w ih =>
      rcases descending_or_rise w with hd | ⟨u, v, a, b, hab, rfl⟩
      · exact Submodule.subset_span ⟨⟨w, hd⟩, rfl⟩
      · rw [word_respectsRewrites rules u v a b hab]
        apply eval_mem_submodule
        exact fun t ht => ih _ (hdec u v a b hab t ht)
  apply le_antisymm le_top
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := (congruence rules).mkₐ_surjective (α := K) x
  change quotientHom rules y ∈ S
  induction y using MonoidAlgebra.induction_on with
  | of x =>
    simpa only [word, freeWord, FreeMonoid.ofList_toList] using hw x.toList
  | add a b ha hb =>
    exact (map_add (quotientHom rules) a b).symm ▸ S.add_mem ha hb
  | smul r a ha =>
    exact (map_smul (quotientHom rules) r a).symm ▸ S.smul_mem r ha

/-- Under a decreasing weight, ordered words are independent exactly when
there is a compatible evaluation into their free coefficient module. -/
theorem orderedWords_linearIndependent_iff_exists_evaluation (rules : Rules n K)
    (weight : Word n → Nat)
    (hdec : ∀ (u v : Word n) (a b : Fin n), a < b → ∀ t ∈ rules a b,
      weight (u ++ t.1 ++ v) < weight (u ++ a :: b :: v)) :
    LinearIndependent K (orderedWord rules) ↔
      ∃ value : Word n → ({w : Word n // Descending w} →₀ K),
        RespectsRewrites rules value ∧
          ∀ w : {w : Word n // Descending w}, value w.val = Finsupp.single w 1 := by
  constructor
  · intro hind
    let b := Module.Basis.mk hind (orderedWords_span_top rules weight hdec).ge
    refine ⟨fun w => b.repr (word rules w), ?_, ?_⟩
    · intro u v a b' hab
      change b.repr (word rules (u ++ a :: b' :: v)) = _
      rw [word_respectsRewrites rules u v a b' hab]
      exact eval_comp_linearMap (rules a b') b.repr.toLinearMap _
    · intro w
      change b.repr (orderedWord rules w) = _
      have hb : b w = orderedWord rules w := Module.Basis.mk_apply _ _ _
      rw [← hb, Module.Basis.repr_self]
  · rintro ⟨value, hv, hordered⟩
    exact orderedWords_linearIndependent_of_evaluation rules value hv hordered

/-- A compatible coordinate evaluation and a decreasing weight give a PBW basis. -/
noncomputable def orderedBasisOfEvaluation (rules : Rules n K) (weight : Word n → Nat)
    (hdec : ∀ (u v : Word n) (a b : Fin n), a < b → ∀ t ∈ rules a b,
      weight (u ++ t.1 ++ v) < weight (u ++ a :: b :: v))
    (value : Word n → ({w : Word n // Descending w} →₀ K))
    (hv : RespectsRewrites rules value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.val = Finsupp.single w 1) :
    Module.Basis {w : Word n // Descending w} K (Presented rules) :=
  Module.Basis.mk (orderedWords_linearIndependent_of_evaluation rules value hv hordered)
    (orderedWords_span_top rules weight hdec).ge

@[simp]
theorem orderedBasisOfEvaluation_apply (rules : Rules n K) (weight : Word n → Nat)
    (hdec : ∀ (u v : Word n) (a b : Fin n), a < b → ∀ t ∈ rules a b,
      weight (u ++ t.1 ++ v) < weight (u ++ a :: b :: v))
    (value : Word n → ({w : Word n // Descending w} →₀ K))
    (hv : RespectsRewrites rules value)
    (hordered : ∀ w : {w : Word n // Descending w}, value w.val = Finsupp.single w 1)
    (w : {w : Word n // Descending w}) :
    orderedBasisOfEvaluation rules weight hdec value hv hordered w = orderedWord rules w :=
  Module.Basis.mk_apply _ _ _

end DiffusionAlgebras.WeightedSupport
