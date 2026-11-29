module

public import DiffusionAlgebras.DiamondPBW
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Module

/-!
# Blending along the active generators

We formalize the cross-block rule in §3.4 of Pyatov and Twarock,
"Construction of Diffusion Algebras" (arXiv:math/0202068).
All blocks include the active generators, and the relative order of any
block is inherited from the ambient linear order. The partition of the
inactive indices from equations (20)–(23) is recovered by a quotient of
the graph of nonzero rates.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K B : Type*} [LinearOrder I] [Ring K]

/-- The table on a subset of the ordered alphabet, with its induced order. -/
def restrictAlphabet (p : Parameters I K) (s : I → Prop) :
    Parameters {i // s i} K where
  g i j := p.g i j
  x i := p.x i

/-- The common active indices together with one block of inactive indices. -/
def blockAlphabet (p : Parameters I K) (label : I → B) (b : B) : I → Prop :=
  fun i => p.x i ≠ 0 ∨ label i = b

/-- The local rate table for a block in a blend. -/
def blockRestriction (p : Parameters I K) (label : I → B) (b : B) :
    Parameters {i // p.blockAlphabet label b i} K :=
  p.restrictAlphabet (p.blockAlphabet label b)

open Classical in
/-- The only rates changed by a blend are reverse rates joining inactive
indices with distinct block labels. Forward rates are left as supplied. -/
noncomputable def blend (p : Parameters I K) (label : I → B) : Parameters I K where
  g a b := if b < a ∧ p.x a = 0 ∧ p.x b = 0 ∧ label a ≠ label b then 0 else p.g a b
  x := p.x

@[simp] theorem blend_x (p : Parameters I K) (label : I → B) (a : I) :
    (p.blend label).x a = p.x a := rfl

theorem blend_g_of_lt (p : Parameters I K) (label : I → B) {a b : I} (hab : a < b) :
    (p.blend label).g a b = p.g a b := by
  simp [blend, not_lt_of_gt hab]

theorem blend_reverse_g_of_ne (p : Parameters I K) (label : I → B) {a b : I}
    (hab : a < b) (ha : p.x a = 0) (hb : p.x b = 0) (hne : label a ≠ label b) :
    (p.blend label).g b a = 0 := by
  simp [blend, hab, ha, hb, Ne.symm hne]

/-- Forward nonvanishing is unchanged by blending. -/
@[simp] theorem blend_forwardNonzero_iff (p : Parameters I K) (label : I → B) :
    (p.blend label).ForwardNonzero ↔ p.ForwardNonzero := by
  constructor <;> intro h a b hab <;> simpa only [blend_g_of_lt p label hab] using! h a b hab

/-- Two letters can share a block whenever one is active or their labels agree. -/
def ShareBlock (p : Parameters I K) (label : I → B) (a b : I) : Prop :=
  p.x a = 0 → p.x b = 0 → label a = label b

omit [LinearOrder I] in
theorem ShareBlock.symm {p : Parameters I K} {label : I → B} {a b : I}
    (h : p.ShareBlock label a b) : p.ShareBlock label b a :=
  fun hb ha => (h ha hb).symm

omit [LinearOrder I] in
theorem shareBlock_of_mem (p : Parameters I K) (label : I → B) {q : B} {a b : I}
    (ha : p.blockAlphabet label q a) (hb : p.blockAlphabet label q b) :
    p.ShareBlock label a b := by
  intro hxa hxb
  exact (ha.resolve_left (not_ne_iff.mpr hxa)).trans (hb.resolve_left (not_ne_iff.mpr hxb)).symm

theorem blend_g_of_shareBlock (p : Parameters I K) (label : I → B) {a b : I}
    (h : p.ShareBlock label a b) : (p.blend label).g a b = p.g a b := by
  unfold blend
  apply ite_eq_right
  rintro ⟨_, ha, hb, hne⟩
  exact hne (h ha hb)

/-- The blend preserves each block table, including its entire active core. -/
theorem blend_blockRestriction (p : Parameters I K) (label : I → B) (q : B) :
    (p.blend label).blockRestriction label q = p.blockRestriction label q := by
  let T := {i // p.blockAlphabet label q i}
  apply congrArg (fun rate : T → T → K => Parameters.mk rate (fun i => p.x i.val))
  funext a b
  exact p.blend_g_of_shareBlock label (p.shareBlock_of_mem label a.property b.property)

/-- Forward rates in a block retain the nonvanishing of the ambient table. -/
theorem blockRestriction_forwardNonzero (p : Parameters I K) (label : I → B) (q : B)
    (hf : p.ForwardNonzero) : (p.blockRestriction label q).ForwardNonzero :=
  fun a b hab => hf a b hab

private theorem blend_triangle_of_shareBlock (p : Parameters I K) (label : I → B) {a b c : I}
    (hab : p.ShareBlock label a b) (hac : p.ShareBlock label a c)
    (hbc : p.ShareBlock label b c) :
    (p.blend label).triangle a b c = p.triangle a b c := by
  simp only [triangle, blend_g_of_shareBlock p label hab, blend_g_of_shareBlock p label hac,
    blend_g_of_shareBlock p label hbc, blend_g_of_shareBlock p label hab.symm,
    blend_g_of_shareBlock p label hac.symm, blend_g_of_shareBlock p label hbc.symm, blend_x]

omit [LinearOrder I] in
private theorem exists_blockAlphabet_of_shareBlock (p : Parameters I K) (label : I → B)
    {a b c : I} (hab : p.ShareBlock label a b) (hac : p.ShareBlock label a c)
    (hbc : p.ShareBlock label b c) :
    ∃ q : B, p.blockAlphabet label q a ∧ p.blockAlphabet label q b ∧
      p.blockAlphabet label q c := by
  classical
  by_cases ha : p.x a = 0
  · refine ⟨label a, Or.inr rfl, ?_, ?_⟩
    · by_cases hb : p.x b = 0
      · exact Or.inr (hab ha hb).symm
      · exact Or.inl hb
    · by_cases hc : p.x c = 0
      · exact Or.inr (hac ha hc).symm
      · exact Or.inl hc
  · by_cases hb : p.x b = 0
    · refine ⟨label b, Or.inl ha, Or.inr rfl, ?_⟩
      by_cases hc : p.x c = 0
      · exact Or.inr (hbc hb hc).symm
      · exact Or.inl hc
    · exact ⟨label c, Or.inl ha, Or.inl hb, Or.inr rfl⟩

/-- A blend passes the six equations exactly when each block together with the
common active generators passes them. A triple outside every such block has
two inactive indices in distinct blocks, so the cross-block reverse rate
makes its only potentially nonzero diamond equation vanish. -/
theorem blend_diamond_iff (p : Parameters I K) (label : I → B) :
    (p.blend label).Diamond ↔ ∀ q, (p.blockRestriction label q).Diamond := by
  classical
  constructor
  · intro hd q a b c hab hbc
    have hAB := p.shareBlock_of_mem label a.property b.property
    have hAC := p.shareBlock_of_mem label a.property c.property
    have hBC := p.shareBlock_of_mem label b.property c.property
    change (p.triangle (a : I) (b : I) (c : I)).Diamond
    rw [← p.blend_triangle_of_shareBlock label hAB hAC hBC]
    exact hd a b c hab hbc
  · intro hd a b c hab hbc
    by_cases hAB : p.ShareBlock label a b
    · by_cases hAC : p.ShareBlock label a c
      · by_cases hBC : p.ShareBlock label b c
        · obtain ⟨q, ha, hb, hc⟩ := p.exists_blockAlphabet_of_shareBlock label hAB hAC hBC
          rw [p.blend_triangle_of_shareBlock label hAB hAC hBC]
          exact hd q ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
        · simp only [ShareBlock, not_imp] at hBC
          obtain ⟨hb, hc, hne⟩ := hBC
          simp only [triangle, Triangle.Diamond, blend_x, hb, hc,
            blend_reverse_g_of_ne p label hbc hb hc hne, zero_mul, mul_zero, and_self]
      · simp only [ShareBlock, not_imp] at hAC
        obtain ⟨ha, hc, hne⟩ := hAC
        simp only [triangle, Triangle.Diamond, blend_x, ha, hc,
          blend_reverse_g_of_ne p label (lt_trans hab hbc) ha hc hne,
          zero_mul, mul_zero, and_self]
    · simp only [ShareBlock, not_imp] at hAB
      obtain ⟨ha, hb, hne⟩ := hAB
      simp only [triangle, Triangle.Diamond, blend_x, ha, hb,
        blend_reverse_g_of_ne p label hab ha hb hne, zero_mul, mul_zero, and_self]

/-- Equation (38) in the presented algebra, for increasing indices in
distinct inactive blocks. -/
theorem blend_generator_mul_eq_zero {F : Type*} [Field F] (p : Parameters I F)
    (label : I → B) (hf : p.ForwardNonzero) {a b : I} (hab : a < b)
    (ha : p.x a = 0) (hb : p.x b = 0) (hne : label a ≠ label b) :
    (p.blend label).generator a * (p.blend label).generator b = 0 := by
  rw [(p.blend label).generator_rewrite hab ((p.blend_forwardNonzero_iff label).mpr hf _ _ hab)]
  simp only [blend_reverse_g_of_ne p label hab ha hb hne, blend_x, ha, hb,
    zero_div]
  module

/-- Edges of the inactive graph of equations (22)–(23). -/
def InactiveEdge (p : Parameters I K) (a b : I) : Prop :=
  p.x a = 0 ∧ p.x b = 0 ∧ a ≠ b ∧ p.g a b ≠ 0 ∧ p.g b a ≠ 0

instance inactiveEdge_symm (p : Parameters I K) : Std.Symm p.InactiveEdge where
  symm := fun _ _ ⟨ha, hb, hab, hforward, hback⟩ => ⟨hb, ha, hab.symm, hback, hforward⟩

/-- A vertex label given by the canonical inactive component partition.
Active indices have singleton classes and are included in every block. -/
def inactiveComponent (p : Parameters I K) (i : I) : Quotient (Relation.EqvGen.setoid p.InactiveEdge) :=
  Quotient.mk _ i

omit [LinearOrder I] in
/-- Equality of inactive component labels means that there is a finite chain
of edges in the inactive graph. -/
theorem inactiveComponent_eq_iff (p : Parameters I K) {a b : I} :
    p.inactiveComponent a = p.inactiveComponent b ↔ Relation.ReflTransGen p.InactiveEdge a b := by
  rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
  exact ⟨fun h => Quotient.exact h, fun h => @Quotient.sound _ (Relation.EqvGen.setoid _) a b h⟩

/-- Nonzero forward rates let a nonzero inactive reverse rate detect
an edge in the canonical component graph. -/
theorem inactive_reverse_zero_of_different_components (p : Parameters I K) (hf : p.ForwardNonzero)
    {a b : I} (hab : a < b) (ha : p.x a = 0) (hb : p.x b = 0)
    (hne : p.inactiveComponent a ≠ p.inactiveComponent b) : p.g b a = 0 := by
  by_contra hback
  have hedge : p.InactiveEdge a b := ⟨ha, hb, hab.ne, hf a b hab, hback⟩
  exact hne ((p.inactiveComponent_eq_iff).mpr (Relation.ReflTransGen.single hedge))

/-- A table that already has zero cross-block reverse rates is fixed by the blend. -/
theorem blend_eq_self_of_crossBlockReverseZero (p : Parameters I K) (label : I → B)
    (hzero : ∀ a b, a < b → p.x a = 0 → p.x b = 0 → label a ≠ label b → p.g b a = 0) :
    p.blend label = p := by
  classical
  cases p with
  | mk g x =>
    simp only [blend, Parameters.mk.injEq, and_true]
    funext a b
    split
    next h =>
      obtain ⟨hab, ha, hb, hne⟩ := h
      exact (hzero b a hab hb ha hne.symm).symm
    next => rfl

/-- The canonical blocks recover the original rate table. Each suppressed
reverse rate already vanishes by the component decomposition. -/
theorem blend_inactiveComponent (p : Parameters I K) (hf : p.ForwardNonzero) :
    p.blend p.inactiveComponent = p := by
  refine p.blend_eq_self_of_crossBlockReverseZero p.inactiveComponent ?_
  exact fun _ _ hab ha hb hne => p.inactive_reverse_zero_of_different_components hf hab ha hb hne

/-- The rate-table classification problem reduces to the canonical
restrictions. For fixed nonzero forward rates the proof uses only the
six explicitly stated diamond equations. -/
theorem diamond_iff_inactiveComponent_restrictions (p : Parameters I K) (hf : p.ForwardNonzero) :
    p.Diamond ↔ ∀ q, (p.blockRestriction p.inactiveComponent q).Diamond := by
  simpa only [p.blend_inactiveComponent hf] using p.blend_diamond_iff p.inactiveComponent

/-- A collection of separately supplied rate tables on the common active
alphabet and the individual inactive blocks. -/
abbrev BlockRates (x : I → K) (label : I → B) :=
  (q : B) → {i // x i ≠ 0 ∨ label i = q} → {i // x i ≠ 0 ∨ label i = q} → K

/-- The common source parameters and the local rates of one supplied block. -/
def localBlockParameters (x : I → K) (label : I → B)
    (rates : BlockRates x label) (q : B) : Parameters {i // x i ≠ 0 ∨ label i = q} K :=
  ⟨rates q, fun i => x i.val⟩

/-- Blocks that overlap on the active core must give the same rates there. -/
def AgreeOnActive (x : I → K) (label : I → B) (rates : BlockRates x label) : Prop :=
  ∀ (q r : B) (a b : I) (ha : x a ≠ 0) (hb : x b ≠ 0),
    rates q ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩ = rates r ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩

open Classical in
/-- Blend separately given blocks in their common ambient order. On pairs
of inactive indices from distinct blocks, assign the supplied forward rate
and a zero reverse rate as in (38). -/
noncomputable def blendBlocks (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K) : Parameters I K where
  x := x
  g a b :=
    if ha : x a ≠ 0 ∨ label a = label b then
      rates (label b) ⟨a, ha⟩ ⟨b, Or.inr rfl⟩
    else if hb : x b ≠ 0 then
      rates (label a) ⟨a, Or.inr rfl⟩ ⟨b, Or.inl hb⟩
    else if a < b then crossForward a b else 0

private theorem blendBlocks_g_of_mem (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K)
    (hCore : AgreeOnActive x label rates) {q : B}
    (a b : {i // x i ≠ 0 ∨ label i = q}) :
    (blendBlocks x label rates crossForward).g a b = rates q a b := by
  classical
  rcases a with ⟨a, hA⟩
  rcases b with ⟨b, hB⟩
  by_cases hab : x a ≠ 0 ∨ label a = label b
  · simp only [blendBlocks, dite_eq_left hab]
    by_cases hqb : label b = q
    · subst q
      rfl
    · have hxb : x b ≠ 0 := hB.resolve_right hqb
      by_cases hxa : x a ≠ 0
      · exact hCore (label b) q a b hxa hxb
      · exact (hqb ((hab.resolve_left hxa).symm.trans (hA.resolve_left hxa))).elim
  · have hxa : ¬ x a ≠ 0 := fun ha => hab (Or.inl ha)
    have hqa : label a = q := hA.resolve_left hxa
    by_cases hxb : x b ≠ 0
    · subst q
      simp only [blendBlocks, dite_eq_right hab, dite_eq_left hxb]
    · exact (hab (Or.inr (hqa.trans (hB.resolve_left hxb).symm))).elim

/-- The global blend realizes every supplied block, with the agreed core. -/
theorem blendBlocks_blockRestriction (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K)
    (hCore : AgreeOnActive x label rates) (q : B) :
    (blendBlocks x label rates crossForward).blockRestriction label q =
      localBlockParameters x label rates q := by
  let T := {i // x i ≠ 0 ∨ label i = q}
  apply congrArg (fun rate : T → T → K => Parameters.mk rate (fun i => x i.val))
  funext a b
  exact blendBlocks_g_of_mem x label rates crossForward hCore a b

/-- The specified forward rate is used exactly on a cross-block inactive pair. -/
theorem blendBlocks_g_of_inactive_cross (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K) {a b : I}
    (ha : x a = 0) (hb : x b = 0) (hne : label a ≠ label b) :
    (blendBlocks x label rates crossForward).g a b = if a < b then crossForward a b else 0 := by
  classical
  simp [blendBlocks, ha, hb, hne]

/-- The general block construction retains the forward-nonzero condition. -/
theorem blendBlocks_forwardNonzero (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K)
    (hCore : AgreeOnActive x label rates)
    (hf : ∀ q, (localBlockParameters x label rates q).ForwardNonzero)
    (hCross : ∀ a b, a < b → x a = 0 → x b = 0 → label a ≠ label b →
      crossForward a b ≠ 0) : (blendBlocks x label rates crossForward).ForwardNonzero := by
  classical
  intro a b hab
  by_cases hAB : (blendBlocks x label rates crossForward).ShareBlock label a b
  · have hAA : (blendBlocks x label rates crossForward).ShareBlock label a a := fun _ _ => rfl
    obtain ⟨q, ha, hb, _⟩ :=
      (blendBlocks x label rates crossForward).exists_blockAlphabet_of_shareBlock label hAB hAA hAB.symm
    rw [blendBlocks_g_of_mem x label rates crossForward hCore (q := q) ⟨a, ha⟩ ⟨b, hb⟩]
    exact hf q ⟨a, ha⟩ ⟨b, hb⟩ hab
  · simp only [ShareBlock, blendBlocks, not_imp] at hAB
    obtain ⟨ha, hb, hne⟩ := hAB
    simpa only [blendBlocks_g_of_inactive_cross x label rates crossForward ha hb hne,
      ite_eq_left hab] using hCross a b hab ha hb hne

/-- The separately supplied, compatible blocks yield a diamond table if and
only if each supplied block is itself a diamond table. -/
theorem blendBlocks_diamond_iff (x : I → K) (label : I → B)
    (rates : BlockRates x label) (crossForward : I → I → K)
    (hCore : AgreeOnActive x label rates) :
    (blendBlocks x label rates crossForward).Diamond ↔
      ∀ q, (localBlockParameters x label rates q).Diamond := by
  let p := blendBlocks x label rates crossForward
  have hBlend : p.blend label = p := by
    apply p.blend_eq_self_of_crossBlockReverseZero label
    intro a b hab ha hb hne
    simp [p, blendBlocks_g_of_inactive_cross x label rates crossForward hb ha hne.symm,
      not_lt_of_gt hab]
  have hh := p.blend_diamond_iff label
  rw [hBlend] at hh
  apply hh.trans
  exact forall_congr' fun q =>
    Iff.of_eq (congrArg Parameters.Diamond
      (blendBlocks_blockRestriction x label rates crossForward hCore q))

/-- Blending the restrictions of one table agrees with cutting only its
cross-block reverse rates. The original forward rates supply the missing
cross-block entries. -/
theorem blendBlocks_restrictions_eq_blend (p : Parameters I K) (label : I → B) :
    blendBlocks p.x label (fun q => (p.blockRestriction label q).g) p.g = p.blend label := by
  classical
  cases p with
  | mk g x =>
    apply congrArg (fun rate : I → I → K => Parameters.mk rate x)
    funext a b
    by_cases hxa : x a = 0
    · by_cases hxb : x b = 0
      · by_cases hLabel : label a = label b
        · simp [blockRestriction, restrictAlphabet, hxa, hxb, hLabel]
        · rcases lt_trichotomy a b with hab | rfl | hba
          · simp [hxa, hxb, hLabel, hab, not_lt_of_gt hab]
          · exact (hLabel rfl).elim
          · simp [hxa, hxb, hLabel, hba, not_lt_of_gt hba]
      · simp [blockRestriction, restrictAlphabet, hxa, hxb]
    · simp [blockRestriction, restrictAlphabet, hxa]

/-- Every forward-nonzero table is obtained by blending its separately
restricted canonical component blocks. This is reconstruction at the level
of all the parameters, before classifying the individual blocks. -/
theorem blendBlocks_inactiveComponent (p : Parameters I K) (hf : p.ForwardNonzero) :
    blendBlocks p.x p.inactiveComponent (fun q => (p.blockRestriction p.inactiveComponent q).g)
      p.g = p :=
  (p.blendBlocks_restrictions_eq_blend p.inactiveComponent).trans (p.blend_inactiveComponent hf)

/-- With forward-nonzero inputs, the separately supplied blocks yield a
PBW basis for the blended presentation exactly when all their local
diamond equations hold. Spanning follows from forward nonvanishing. -/
theorem blendBlocks_orderedWords_linearIndependent_iff {n : Nat} {F : Type*} [Field F]
    (x : Fin n → F) (label : Fin n → B) (rates : BlockRates x label)
    (crossForward : Fin n → Fin n → F) (hCore : AgreeOnActive x label rates)
    (hf : ∀ q, (localBlockParameters x label rates q).ForwardNonzero)
    (hCross : ∀ a b, a < b → x a = 0 → x b = 0 → label a ≠ label b →
      crossForward a b ≠ 0) :
    LinearIndependent F (blendBlocks x label rates crossForward).orderedWord ↔
      ∀ q, (localBlockParameters x label rates q).Diamond :=
  ((blendBlocks x label rates crossForward).orderedWords_linearIndependent_iff_diamond
    (blendBlocks_forwardNonzero x label rates crossForward hCore hf hCross)).trans
      (blendBlocks_diamond_iff x label rates crossForward hCore)

/-- The canonical descending-word PBW basis of a blend of diamond blocks. -/
noncomputable def blendBlocks_pbwBasis {n : Nat} {F : Type*} [Field F]
    (x : Fin n → F) (label : Fin n → B) (rates : BlockRates x label)
    (crossForward : Fin n → Fin n → F) (hCore : AgreeOnActive x label rates)
    (hf : ∀ q, (localBlockParameters x label rates q).ForwardNonzero)
    (hCross : ∀ a b, a < b → x a = 0 → x b = 0 → label a ≠ label b →
      crossForward a b ≠ 0) (hd : ∀ q, (localBlockParameters x label rates q).Diamond) :
    Module.Basis {w : Word n // Descending w} F (blendBlocks x label rates crossForward).Presented :=
  (blendBlocks x label rates crossForward).pbwBasis
    (blendBlocks_forwardNonzero x label rates crossForward hCore hf hCross)
    ((blendBlocks_diamond_iff x label rates crossForward hCore).mpr hd)

end DiffusionAlgebras.Parameters
