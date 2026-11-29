module

public import DiffusionAlgebras.BlendingNecessity
public import DiffusionAlgebras.GlobalActive
import Mathlib.Tactic.Push

/-!
# Mixed rates for type A(I)

The binary coefficients of an inactive generator linked in both directions
to an active generator are symmetric and independent of the active index.
The conclusion propagates to its entire inactive component. This gives
Lemma 3.4(2) and the `S` relations in (31) of Pyatov–Twarock.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K]

/-- In a type-B triple with symmetric active rates, a bidirectional mixed
pair forces all four mixed rates to coincide. -/
private theorem ai_mixed_triple (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond) {i j s : I}
    (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) (hs : p.x s = 0)
    (hcore : p.g i j = p.g j i)
    (hseed : (p.g i s ≠ 0 ∧ p.g s i ≠ 0) ∨ (p.g j s ≠ 0 ∧ p.g s j ≠ 0)) :
    p.g i s = p.g s i ∧ p.g j s = p.g s j ∧ p.g i s = p.g j s := by
  have hni : i ≠ s := fun h => hi (h ▸ hs)
  have hnj : j ≠ s := fun h => hj (h ▸ hs)
  rcases lt_or_gt_of_ne hni with his | hsi
  · rcases lt_or_gt_of_ne hnj with hjs | hsj
    · rcases ((p.triangle i j s).diamond_iff_typeB_right_zero (hf.triangle hij hjs)
          hi hj hs).mp (hd i j s hij hjs) with ⟨hsi, hsj, hEq⟩ | ⟨hsi, hsj, _⟩
      · change p.g s i = p.g j s at hsi
        change p.g s j = p.g i s at hsj
        change (p.g i j - p.g j i) + p.g j s = p.g i s at hEq
        rw [hcore, sub_self, zero_add] at hEq
        exact ⟨hEq.symm.trans hsi.symm, hEq.trans hsj.symm, hEq.symm⟩
      · exact (hseed.elim (fun h => h.2 hsi) (fun h => h.2 hsj)).elim
    · rcases ((p.triangle i s j).diamond_iff_typeB_middle_zero
          hi hs hj).mp (hd i s j his hsj) with ⟨hrev, hfwd, hEq⟩ | ⟨hsi, hjs⟩
      · change p.g s i = p.g j s at hrev
        change p.g i s = p.g s j at hfwd
        change p.g i j - p.g j i = p.g i s - p.g s i at hEq
        rw [hcore, sub_self] at hEq
        have hsym := sub_eq_zero.mp hEq.symm
        exact ⟨hsym, hrev.symm.trans (hsym.symm.trans hfwd), hsym.trans hrev⟩
      · exact (hseed.elim (fun h => h.2 hsi) (fun h => h.1 hjs)).elim
  · rcases ((p.triangle s i j).diamond_iff_typeB_left_zero (hf.triangle hsi hij)
        hs hi hj).mp (hd s i j hsi hij) with ⟨his, hjs, hEq⟩ | ⟨his, hjs, _⟩
    · change p.g i s = p.g s j at his
      change p.g j s = p.g s i at hjs
      change (p.g i j - p.g j i) + p.g s i = p.g s j at hEq
      rw [hcore, sub_self, zero_add] at hEq
      exact ⟨his.trans hEq.symm, hjs.trans hEq, his.trans (hEq.symm.trans hjs.symm)⟩
    · exact (hseed.elim (fun h => h.1 his) (fun h => h.1 hjs)).elim

/-- At an inactive vertex with a bidirectional mixed pair, the mixed rates
are a single nonzero scalar. At least two active vertices suffice. -/
theorem ai_mixed_rate_of_bidirectional (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    (hcore : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 → p.g i j = p.g j i)
    {r j : I} (hr : p.x r = 0) (hj : p.x j ≠ 0)
    (hseed : p.g j r ≠ 0 ∧ p.g r j ≠ 0)
    (hactive : ∃ k, k ≠ j ∧ p.x k ≠ 0) :
    ∃ g : K, g ≠ 0 ∧ ∀ i, p.x i ≠ 0 → p.g i r = g ∧ p.g r i = g := by
  have others (i : I) (hij : i ≠ j) (hi : p.x i ≠ 0) :
      p.g i r = p.g r i ∧ p.g j r = p.g r j ∧ p.g i r = p.g j r := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact p.ai_mixed_triple hf hd hij hi hj hr (hcore i j hij hi hj) (Or.inr hseed)
    · obtain ⟨hjEq, hiEq, hEq⟩ :=
        p.ai_mixed_triple hf hd hji hj hi hr (hcore j i hji hj hi) (Or.inl hseed)
      exact ⟨hiEq, hjEq, hEq.symm⟩
  obtain ⟨k, hkj, hk⟩ := hactive
  have hsym := (others k hkj hk).2.1
  refine ⟨p.g j r, hseed.1, fun i hi => ?_⟩
  by_cases hij : i = j
  · subst i
    exact ⟨rfl, hsym.symm⟩
  · obtain ⟨hiEq, _, hEq⟩ := others i hij hi
    exact ⟨hEq, hiEq.symm.trans hEq⟩

/-- Lemma 3.4(2) and the `S` part of (31). If an inactive component has a
bidirectional mixed pair, every inactive member `s` has a nonzero scalar
`g_s` with both mixed rates equal to `g_s` for every active index. -/
theorem ai_mixed_rate_of_component_eq (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    (hcore : ∀ i j, i < j → p.x i ≠ 0 → p.x j ≠ 0 → p.g i j = p.g j i)
    {r s j : I} (hr : p.x r = 0) (hs : p.x s = 0) (hj : p.x j ≠ 0)
    (hcomponent : p.inactiveComponent r = p.inactiveComponent s)
    (hseed : p.g j r ≠ 0 ∧ p.g r j ≠ 0)
    (hactive : ∃ k, k ≠ j ∧ p.x k ≠ 0) :
    ∃ g : K, g ≠ 0 ∧ ∀ i, p.x i ≠ 0 → p.g i s = g ∧ p.g s i = g := by
  obtain ⟨g, _, hrates⟩ := p.ai_mixed_rate_of_bidirectional hf hd hcore hr hj hseed hactive
  obtain ⟨hjf, hjr⟩ := hrates j hj
  have hdiff := p.mixedDifference_eq_of_component_eq hd hj hcomponent
  change p.g j r - p.g r j = p.g j s - p.g s j at hdiff
  rw [hjf, hjr, sub_self] at hdiff
  have heq := sub_eq_zero.mp hdiff.symm
  have hnj : j ≠ s := fun h => hj (h ▸ hs)
  have hpair : p.g j s ≠ 0 ∧ p.g s j ≠ 0 := by
    rcases lt_or_gt_of_ne hnj with hjs | hsj
    · exact ⟨hf j s hjs, heq ▸ hf j s hjs⟩
    · exact ⟨heq.symm ▸ hf s j hsj, hf s j hsj⟩
  exact p.ai_mixed_rate_of_bidirectional hf hd hcore hs hj hpair hactive


/-- A pure A(I) restriction on the active alphabet gives symmetric active
rates in the original table. -/
theorem symmetric_core_of_pureAI (p : Parameters I K)
    (hcore : (p.restrictAlphabet fun i => p.x i ≠ 0).PureAI)
    {i j : I} (hij : i < j) (hi : p.x i ≠ 0) (hj : p.x j ≠ 0) :
    p.g i j = p.g j i := by
  obtain ⟨_, _, hrates⟩ := hcore
  obtain ⟨hforward, hreverse⟩ := hrates ⟨i, hi⟩ ⟨j, hj⟩ hij
  exact hforward.trans hreverse.symm

/-- Every vertex in an `S` block has the mixed coefficients of (31).
The case of `S` is the negation of a one-way block, as in (24). -/
theorem ai_S_component_mixed_rate (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    (hcore : (p.restrictAlphabet fun i => p.x i ≠ 0).PureAI)
    (hactive : ∀ j, p.x j ≠ 0 → ∃ k, k ≠ j ∧ p.x k ≠ 0)
    {block : p.InactiveComponent} (hS : ¬ p.IsOneWayBlock block)
    {s : I} (hs : p.x s = 0) (hcomponent : p.inactiveComponent s = block) :
    ∃ g : K, g ≠ 0 ∧ ∀ i, p.x i ≠ 0 → p.g i s = g ∧ p.g s i = g := by
  classical
  unfold IsOneWayBlock at hS
  push Not at hS
  obtain ⟨r, hr, hblock, j, hj, hrev⟩ := hS
  have hnj : j ≠ r := fun h => hj (h ▸ hr)
  have hpair : p.g j r ≠ 0 ∧ p.g r j ≠ 0 := by
    rcases lt_or_gt_of_ne hnj with hjr | hrj
    · exact ⟨hf j r hjr, by simpa only [mixedReverse, ite_eq_left hjr] using hrev⟩
    · exact ⟨by simpa only [mixedReverse, ite_eq_right (not_lt_of_gt hrj)] using hrev,
        hf r j hrj⟩
  exact p.ai_mixed_rate_of_component_eq hf hd
    (fun _ _ hij hi hj => p.symmetric_core_of_pureAI hcore hij hi hj)
    hr hs hj (hblock.trans hcomponent.symm) hpair (hactive j hj)

/-- The commutator relation for an `S` vertex in the presented algebra,
with the multiplication order of (31). -/
theorem ai_S_component_commutator (p : Parameters I K)
    (hf : p.ForwardNonzero) (hd : p.Diamond)
    (hcore : (p.restrictAlphabet fun i => p.x i ≠ 0).PureAI)
    (hactive : ∀ j, p.x j ≠ 0 → ∃ k, k ≠ j ∧ p.x k ≠ 0)
    {block : p.InactiveComponent} (hS : ¬ p.IsOneWayBlock block)
    {s : I} (hs : p.x s = 0) (hcomponent : p.inactiveComponent s = block) :
    ∃ g : K, g ≠ 0 ∧ ∀ i, p.x i ≠ 0 →
      g • (p.generator s * p.generator i - p.generator i * p.generator s) =
        p.x i • p.generator s := by
  obtain ⟨g, hg, hrates⟩ := p.ai_S_component_mixed_rate hf hd hcore hactive hS hs hcomponent
  refine ⟨g, hg, fun i hi => ?_⟩
  obtain ⟨hforward, hreverse⟩ := hrates i hi
  have h := (p.satisfiesRelations_iff_all p.generator).mp p.satisfiesRelations_generator s i
  calc
    g • (p.generator s * p.generator i - p.generator i * p.generator s) =
        g • (p.generator s * p.generator i) - g • (p.generator i * p.generator s) :=
      smul_sub g (p.generator s * p.generator i) (p.generator i * p.generator s)
    _ = p.x i • p.generator s - (0 : K) • p.generator i := by
      simpa only [relationLeft, relationRight, hforward, hreverse, hs] using h
    _ = p.x i • p.generator s :=
      (congrArg (fun z : p.Presented => p.x i • p.generator s - z)
        (zero_smul K (p.generator i))).trans (sub_zero _)

end DiffusionAlgebras.Parameters
