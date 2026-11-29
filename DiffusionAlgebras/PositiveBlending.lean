module

public import DiffusionAlgebras.BlendingNecessity
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Field.Basic

/-!
# Positive rates and the placement of one-way blocks

Equation (36) of Pyatov–Twarock restricts the location of the one-way
components outside the internal active gaps when the rates are
nonnegative. The proof uses the sign of the mixed difference.
-/

@[expose] public section

namespace DiffusionAlgebras.Parameters

variable {I K : Type*} [LinearOrder I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- With positive forward rates an active index cannot lie between two
members of a one-way component. -/
theorem oneWayBlock_no_active_separator_of_pos (p : Parameters I K)
    (hd : p.Diamond) (hpos : ∀ i j, i < j → 0 < p.g i j)
    {block : p.InactiveComponent} (hT : p.IsOneWayBlock block) {a i b : I}
    (hxa : p.x a = 0) (hxb : p.x b = 0)
    (ha : p.inactiveComponent a = block) (hb : p.inactiveComponent b = block)
    (hi : p.x i ≠ 0) (hai : a < i) (hib : i < b) : False := by
  have hleft := (p.oneWayBlock_mixed_rates hd hT hxa ha hi).2 hai
  have hright := (p.oneWayBlock_mixed_rates hd hT hxb hb hi).1 hib
  have hn : 0 < -p.componentOffset hd hi block := hleft.1 ▸ hpos a i hai
  have hp : 0 < p.componentOffset hd hi block := hright.1 ▸ hpos i b hib
  exact (not_lt_of_gt hp) (neg_pos.mp hn)

/-- Equation (36). A one-way component outside the internal gaps must
lie wholly to the left of the active set or wholly to its right. -/
theorem oneWayBlock_at_extreme_of_pos (p : Parameters I K) [Fintype I]
    (hd : p.Diamond) (hpos : ∀ i j, i < j → 0 < p.g i j)
    {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    (hgap : ¬ p.InInternalActiveGap block) :
    (∀ a, p.x a = 0 → p.inactiveComponent a = block → ∀ i, p.x i ≠ 0 → a < i) ∨
    (∀ a, p.x a = 0 → p.inactiveComponent a = block → ∀ i, p.x i ≠ 0 → i < a) := by
  classical
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.mp h
  obtain ⟨a, ha⟩ := not_forall.mp ha
  obtain ⟨b, hb⟩ := not_forall.mp hb
  simp only [not_imp] at ha hb
  obtain ⟨hxa, hca, ha⟩ := ha
  obtain ⟨hxb, hcb, hb⟩ := hb
  obtain ⟨i, hi⟩ := not_forall.mp ha
  obtain ⟨j, hj⟩ := not_forall.mp hb
  simp only [not_imp] at hi hj
  obtain ⟨hxi, hi⟩ := hi
  obtain ⟨hxj, hj⟩ := hj
  have hia : i < a := lt_of_le_of_ne (le_of_not_gt hi) (fun e => hxi (e ▸ hxa))
  have hbj : b < j := lt_of_le_of_ne (le_of_not_gt hj) (fun e => hxj (e ▸ hxb))
  apply hgap (p.inInternalActiveGap_of_enclosed_of_no_separator
    ⟨a, hxa, hca⟩ hxi hxj ?_ ?_)
  · intro c hxc hc
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne (fun e : i = c => hxi (e ▸ hxc)) with hic | hci
      · exact hic
      · exact (p.oneWayBlock_no_active_separator_of_pos hd hpos hT
          hxc hxa hc hca hxi hci hia).elim
    · rcases lt_or_gt_of_ne (fun e : c = j => hxj (e ▸ hxc)) with hcj | hjc
      · exact hcj
      · exact (p.oneWayBlock_no_active_separator_of_pos hd hpos hT
          hxb hxc hcb hc hxj hbj hjc).elim
  · rintro ⟨k, c, d, _, _, hnk, hxc, hc, hxd, hd', hck, hkd⟩
    exact p.oneWayBlock_no_active_separator_of_pos hd hpos hT hxc hxd hc hd' hnk hck hkd

/-- The nonnegative-rate form of (36), using the forward-nonzero
assumption of the presentation. -/
theorem oneWayBlock_at_extreme_of_nonneg (p : Parameters I K) [Fintype I]
    (hf : p.ForwardNonzero) (hd : p.Diamond) (hnonneg : ∀ i j, 0 ≤ p.g i j)
    {block : p.InactiveComponent} (hT : p.IsOneWayBlock block)
    (hgap : ¬ p.InInternalActiveGap block) :
    (∀ a, p.x a = 0 → p.inactiveComponent a = block → ∀ i, p.x i ≠ 0 → a < i) ∨
    (∀ a, p.x a = 0 → p.inactiveComponent a = block → ∀ i, p.x i ≠ 0 → i < a) :=
  p.oneWayBlock_at_extreme_of_pos hd
    (fun i j hij => lt_of_le_of_ne (hnonneg i j) (hf i j hij).symm) hT hgap

end DiffusionAlgebras.Parameters
