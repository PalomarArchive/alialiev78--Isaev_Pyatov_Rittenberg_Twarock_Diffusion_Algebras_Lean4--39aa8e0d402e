module

public import Std

/-!
# Ordered-word reductions for diffusion algebras

In §2 of Isaev, Pyatov, and Rittenberg, the preferred monomials are the words
whose letters are weakly decreasing. When `a < b`, each monomial on the
right-hand side of the rule for `D_a D_b` is either `D_b D_a`, `D_a`, or `D_b`.
The coefficient of a given monomial may be zero. The order below works for
all three possible monomials uniformly, in any left and right context.
-/

public section

namespace DiffusionAlgebras

abbrev Word (n : Nat) := List (Fin n)

@[expose] def Descending {n : Nat} (word : Word n) : Prop :=
  word.Pairwise (fun a b => b ≤ a)

/-- Indicative support of a quadratic-linear rewrite, including terms whose
coefficient might vanish. `SupportStep original result` points forward. -/
inductive SupportStep {n : Nat} : Word n → Word n → Prop where
  | swap (leftContext rightContext : Word n) {a b : Fin n} (hab : a < b) :
      SupportStep (leftContext ++ a :: b :: rightContext) (leftContext ++ b :: a :: rightContext)
  | keepFirst (leftContext rightContext : Word n) {a b : Fin n} (hab : a < b) :
      SupportStep (leftContext ++ a :: b :: rightContext) (leftContext ++ a :: rightContext)
  | keepSecond (leftContext rightContext : Word n) {a b : Fin n} (hab : a < b) :
      SupportStep (leftContext ++ a :: b :: rightContext) (leftContext ++ b :: rightContext)

private def letterSum {n : Nat} : Word n → Nat
  | [] => 0
  | a :: tail => a.val + 1 + letterSum tail

private theorem letterSum_append {n : Nat} (leftContext rightContext : Word n) :
    letterSum (leftContext ++ rightContext) = letterSum leftContext + letterSum rightContext := by
  induction leftContext with
  | nil => simp [letterSum]
  | cons a leftContext ih =>
      simp only [List.cons_append, letterSum, ih]
      omega

/-- The sum of `(position + 1) * (letter.val + 1)` over zero-based positions. -/
def wordReductionWeight {n : Nat} : Word n → Nat
  | [] => 0
  | a :: tail => a.val + 1 + letterSum tail + wordReductionWeight tail

private theorem swap_weight_lt {n : Nat} (leftContext rightContext : Word n)
    {a b : Fin n} (hab : a < b) :
    wordReductionWeight (leftContext ++ b :: a :: rightContext) <
      wordReductionWeight (leftContext ++ a :: b :: rightContext) := by
  change a.val < b.val at hab
  induction leftContext with
  | nil =>
      simp only [List.nil_append, wordReductionWeight, letterSum]
      omega
  | cons x leftContext ih =>
      simp only [List.cons_append, wordReductionWeight, letterSum_append, letterSum]
      omega

private theorem erase_weight_lt {n : Nat} (leftContext rightContext : Word n) (a : Fin n) :
    wordReductionWeight (leftContext ++ rightContext) <
      wordReductionWeight (leftContext ++ a :: rightContext) := by
  induction leftContext with
  | nil =>
      simp only [List.nil_append, wordReductionWeight]
      omega
  | cons x leftContext ih =>
      simp only [List.cons_append, wordReductionWeight, letterSum_append, letterSum]
      omega

/-- Every supported summand has strictly smaller weight, even in context. -/
theorem SupportStep.weight_lt {n : Nat} {original result : Word n}
    (step : SupportStep original result) :
    wordReductionWeight result < wordReductionWeight original := by
  cases step with
  | swap leftContext rightContext hab => exact swap_weight_lt leftContext rightContext hab
  | @keepFirst leftContext rightContext a b hab =>
      simpa only [List.append_assoc, List.singleton_append] using
        erase_weight_lt (leftContext ++ [a]) rightContext b
  | keepSecond leftContext rightContext hab => exact erase_weight_lt leftContext (_ :: rightContext) _

/-- Support reduction terminates on arbitrary words. -/
theorem supportStep_wellFounded (n : Nat) :
    WellFounded (fun result original : Word n => SupportStep original result) :=
  Subrelation.wf (fun step => SupportStep.weight_lt step) (measure wordReductionWeight).wf

private theorem descending_tail {n : Nat} {a : Fin n} {tail : Word n}
    (h : Descending (a :: tail)) : Descending tail :=
  (List.pairwise_cons.mp h).2

theorem descending_or_rise {n : Nat} (word : Word n) :
    Descending word ∨ ∃ (leftContext rightContext : Word n) (a b : Fin n),
      a < b ∧ word = leftContext ++ a :: b :: rightContext := by
  induction word with
  | nil => exact Or.inl List.Pairwise.nil
  | cons a tail ih =>
      rcases ih with htail | ⟨leftContext, rightContext, b, c, hbc, htail⟩
      · cases tail with
        | nil => exact Or.inl (List.pairwise_cons.mpr ⟨by simp, htail⟩)
        | cons b rightContext =>
            by_cases hba : b ≤ a
            · left
              apply List.pairwise_cons.mpr
              refine ⟨?_, htail⟩
              intro c hc
              rcases List.mem_cons.mp hc with hcb | hc
              · simpa only [hcb] using hba
              · exact Fin.le_trans ((List.pairwise_cons.mp htail).1 c hc) hba
            · have hab : a < b := by
                change ¬ b.val ≤ a.val at hba
                change a.val < b.val
                omega
              exact Or.inr ⟨[], rightContext, a, b, hab, rfl⟩
      · exact Or.inr ⟨a :: leftContext, rightContext, b, c, hbc, congrArg (List.cons a) htail⟩

private theorem not_descending_of_rise {n : Nat} (leftContext rightContext : Word n)
    {a b : Fin n} (hab : a < b) : ¬ Descending (leftContext ++ a :: b :: rightContext) := by
  induction leftContext with
  | nil =>
      intro h
      have hba := (List.pairwise_cons.mp h).1 b (by simp)
      change b.val ≤ a.val at hba
      change a.val < b.val at hab
      omega
  | cons x leftContext ih => exact fun h => ih (descending_tail h)

/-- Exactly the weakly decreasing words are irreducible. -/
theorem descending_iff_irreducible {n : Nat} (word : Word n) :
    Descending word ↔ ∀ result, ¬ SupportStep word result := by
  constructor
  · intro hw result hstep
    cases hstep with
    | swap leftContext rightContext hab => exact not_descending_of_rise leftContext rightContext hab hw
    | keepFirst leftContext rightContext hab => exact not_descending_of_rise leftContext rightContext hab hw
    | keepSecond leftContext rightContext hab => exact not_descending_of_rise leftContext rightContext hab hw
  · intro hirr
    rcases descending_or_rise word with hw | ⟨leftContext, rightContext, a, b, hab, rfl⟩
    · exact hw
    · exact (hirr _ (.swap leftContext rightContext hab)).elim

/-- To establish a property on words, it suffices to establish it on ordered
words and show that it propagates backwards from the three summands of the
rewrite rule. This gives spanning when the property is membership in the
linear span of ordered monomials. -/
theorem ordered_word_induction {n : Nat} {P : Word n → Prop}
    (of_ordered : ∀ word, Descending word → P word)
    (of_reduction : ∀ (leftContext rightContext : Word n) (a b : Fin n), a < b →
      P (leftContext ++ b :: a :: rightContext) →
      P (leftContext ++ a :: rightContext) →
      P (leftContext ++ b :: rightContext) →
      P (leftContext ++ a :: b :: rightContext))
    (word : Word n) : P word := by
  induction word using (supportStep_wellFounded n).induction with
  | h word ih =>
      rcases descending_or_rise word with hw | ⟨leftContext, rightContext, a, b, hab, rfl⟩
      · exact of_ordered word hw
      · exact of_reduction leftContext rightContext a b hab
          (ih _ (.swap leftContext rightContext hab))
          (ih _ (.keepFirst leftContext rightContext hab))
          (ih _ (.keepSecond leftContext rightContext hab))

/-- A finite tree recording the choices of adjacent pair needed to expand a
word into ordered monomials. At each fork one keeps all three summands. -/
inductive WordExpansion {n : Nat} : Word n → Type where
  | ordered (word : Word n) (h : Descending word) : WordExpansion word
  | fork (leftContext rightContext : Word n) (a b : Fin n) (hab : a < b)
      (swapped : WordExpansion (leftContext ++ b :: a :: rightContext))
      (first : WordExpansion (leftContext ++ a :: rightContext))
      (second : WordExpansion (leftContext ++ b :: rightContext)) :
      WordExpansion (leftContext ++ a :: b :: rightContext)

/-- Every word has a finite expansion supported on ordered words. -/
theorem exists_word_expansion {n : Nat} (word : Word n) :
    Nonempty (WordExpansion word) := by
  apply ordered_word_induction _ _ word
  · exact fun w hw => ⟨.ordered w hw⟩
  · intro leftContext rightContext a b hab hSwap hFirst hSecond
    rcases hSwap with ⟨swapped⟩
    rcases hFirst with ⟨first⟩
    rcases hSecond with ⟨second⟩
    exact ⟨.fork leftContext rightContext a b hab swapped first second⟩

/-- Fold an expansion in any target in which the ordered words and the
three-term rewrite combinations have been assigned values. -/
@[expose]
def WordExpansion.evaluate {n : Nat} {A : Type u}
    (orderedValue : Word n → A) (combine : Fin n → Fin n → A → A → A → A) :
    {word : Word n} → WordExpansion word → A
  | _, .ordered word _ => orderedValue word
  | _, .fork _ _ a b _ swapped first second =>
      combine a b (evaluate orderedValue combine swapped)
        (evaluate orderedValue combine first) (evaluate orderedValue combine second)

/-- Any interpretation satisfying the context-closed relations evaluates a
finite expansion to the value of its original word. -/
theorem WordExpansion.evaluate_eq {n : Nat} {A : Type u}
    (value : Word n → A) (combine : Fin n → Fin n → A → A → A → A)
    (relation : ∀ (leftContext rightContext : Word n) (a b : Fin n), a < b →
      value (leftContext ++ a :: b :: rightContext) = combine a b
        (value (leftContext ++ b :: a :: rightContext)) (value (leftContext ++ a :: rightContext))
        (value (leftContext ++ b :: rightContext)))
    {word : Word n} (expansion : WordExpansion word) :
    expansion.evaluate value combine = value word := by
  induction expansion with
  | ordered word _ => rfl
  | fork leftContext rightContext a b hab _ _ _ hSwap hFirst hSecond =>
      simp only [evaluate, hSwap, hFirst, hSecond]
      exact (relation leftContext rightContext a b hab).symm

/-- In the homogeneous case, a path records only successive adjacent swaps.
The path keeps the labels of the two letters swapped at each step. -/
inductive SwapPath {n : Nat} : Word n → Word n → Type where
  | refl (word : Word n) : SwapPath word word
  | step (leftContext rightContext : Word n) (a b : Fin n) {result : Word n}
      (hab : a < b) (tail : SwapPath (leftContext ++ b :: a :: rightContext) result) :
      SwapPath (leftContext ++ a :: b :: rightContext) result

theorem SwapPath.perm {n : Nat} {word result : Word n}
    (path : SwapPath word result) : word.Perm result := by
  induction path with
  | refl word => exact List.Perm.refl word
  | step leftContext rightContext a b _ _ ih =>
      exact (List.Perm.append_left leftContext (.swap b a rightContext)).trans ih

private theorem le_of_mem_cons_descending {n : Nat} {a b : Fin n} {tail : Word n}
    (ordered : Descending (a :: tail)) (member : b ∈ a :: tail) : b ≤ a := by
  rcases List.mem_cons.mp member with rfl | inTail
  · exact Fin.le_refl b
  · exact (List.pairwise_cons.mp ordered).1 b inTail

/-- A permutation of a word has at most one descending form. -/
theorem descending_eq_of_perm {n : Nat} {left right : Word n}
    (orderedLeft : Descending left) (orderedRight : Descending right)
    (perm : left.Perm right) : left = right := by
  induction left generalizing right with
  | nil => exact perm.nil_eq
  | cons a leftTail ih =>
      cases right with
      | nil => exact perm.eq_nil
      | cons b rightTail =>
          have hab : a ≤ b := le_of_mem_cons_descending orderedRight
            (perm.mem_iff.mp (by simp))
          have hba : b ≤ a := le_of_mem_cons_descending orderedLeft
            (perm.mem_iff.mpr (by simp))
          have heq : a = b := Fin.le_antisymm hab hba
          subst b
          exact congrArg (List.cons a) (ih (descending_tail orderedLeft)
            (descending_tail orderedRight) perm.cons_inv)

/-- Every word can be sorted using only the adjacent-swap rule. -/
theorem exists_descending_swap_path {n : Nat} (word : Word n) :
    ∃ result, Descending result ∧ Nonempty (SwapPath word result) := by
  induction word using (supportStep_wellFounded n).induction with
  | h word ih =>
      rcases descending_or_rise word with hw | ⟨leftContext, rightContext, a, b, hab, rfl⟩
      · exact ⟨word, hw, ⟨.refl word⟩⟩
      · rcases ih _ (.swap leftContext rightContext hab) with ⟨result, ordered, ⟨tail⟩⟩
        exact ⟨result, ordered, ⟨.step leftContext rightContext a b hab tail⟩⟩

private def letterCount {n : Nat} (letter : Fin n) : Word n → Nat
  | [] => 0
  | a :: tail => (if a = letter then 1 else 0) + letterCount letter tail

private theorem letterCount_append {n : Nat} (letter : Fin n)
    (leftContext rightContext : Word n) :
    letterCount letter (leftContext ++ rightContext) =
      letterCount letter leftContext + letterCount letter rightContext := by
  induction leftContext with
  | nil => simp [letterCount]
  | cons a leftContext ih =>
      simp only [List.cons_append, letterCount, ih]
      omega

/-- The number of occurrences of the ordered pair of letters `(a,b)` at
positions `i < j`. For `a < b` these are inversions of descending order. -/
def pairMultiplicity {n : Nat} (a b : Fin n) : Word n → Nat
  | [] => 0
  | c :: tail => (if c = a then letterCount b tail else 0) + pairMultiplicity a b tail

theorem pairMultiplicity_swap {n : Nat} (leftContext rightContext : Word n)
    {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    pairMultiplicity c d (leftContext ++ a :: b :: rightContext) =
      pairMultiplicity c d (leftContext ++ b :: a :: rightContext) +
        if a = c ∧ b = d then 1 else 0 := by
  have hnotReverse : ¬ (a = d ∧ b = c) := by
    rintro ⟨had, hbc⟩
    rw [had, hbc] at hab
    change d.val < c.val at hab
    change c.val < d.val at hcd
    omega
  induction leftContext with
  | nil =>
      simp only [List.nil_append, pairMultiplicity, letterCount]
      by_cases hac : a = c <;> by_cases hbc : b = c <;>
        by_cases had : a = d <;> by_cases hbd : b = d <;>
        simp_all <;> omega
  | cons x leftContext ih =>
      simp only [List.cons_append, pairMultiplicity, letterCount_append, letterCount]
      by_cases hx : x = c <;> simp [hx] <;> omega

/-- Count the steps swapping the indicated pair of letters. -/
def SwapPath.swapCount {n : Nat} (a b : Fin n) :
    {word result : Word n} → SwapPath word result → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ _ c d _ tail =>
      (if c = a ∧ d = b then 1 else 0) + swapCount a b tail

theorem SwapPath.pairMultiplicity_eq {n : Nat} {word result : Word n}
    (path : SwapPath word result) {a b : Fin n} (hab : a < b) :
    pairMultiplicity a b word = pairMultiplicity a b result + path.swapCount a b := by
  induction path with
  | refl word => simp [swapCount]
  | step leftContext rightContext c d hcd _ ih =>
      simp only [swapCount]
      rw [pairMultiplicity_swap leftContext rightContext hcd hab, ih]
      omega

/-- Any two complete swap paths agree on both the final word and the
multiplicity of each scalar factor contributed by swapping two letters.
This is the path-independence needed for the homogeneous relations. -/
theorem SwapPath.unique_sorted {n : Nat} {word result₁ result₂ : Word n}
    (path₁ : SwapPath word result₁) (path₂ : SwapPath word result₂)
    (ordered₁ : Descending result₁) (ordered₂ : Descending result₂) :
    result₁ = result₂ ∧ ∀ a b : Fin n, a < b → path₁.swapCount a b = path₂.swapCount a b := by
  have same := descending_eq_of_perm ordered₁ ordered₂ (path₁.perm.symm.trans path₂.perm)
  refine ⟨same, ?_⟩
  intro a b hab
  have count₁ := path₁.pairMultiplicity_eq hab
  have count₂ := path₂.pairMultiplicity_eq hab
  rw [congrArg (pairMultiplicity a b) same] at count₁
  omega

end DiffusionAlgebras
