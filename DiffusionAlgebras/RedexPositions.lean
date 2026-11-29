module

public import DiffusionAlgebras.WordReduction

/-!
Two distinguished adjacent pairs in a list either coincide, overlap at one
letter, or are disjoint. Explicit contexts in these alternatives allow
coherence proofs to compare the two first reductions of a word.
-/

public section

namespace DiffusionAlgebras

universe u

private theorem compare_redex_decompositions_forward
    {α : Type u} {u v u' v' m : List α} {a b a' b' : α}
    (hp : u' = u ++ m) (hs : a :: b :: v = m ++ a' :: b' :: v') :
    (u = u' ∧ a = a' ∧ b = b' ∧ v = v') ∨
    (u' = u ++ [a] ∧ a' = b ∧ v = b' :: v') ∨
    (∃ m, u' = u ++ a :: b :: m ∧ v = m ++ a' :: b' :: v') := by
  cases m with
  | nil =>
    simp only [List.append_nil] at hp
    simp only [List.nil_append, List.cons.injEq] at hs
    exact Or.inl ⟨hp.symm, hs⟩
  | cons x m =>
    simp only [List.cons_append, List.cons.injEq] at hs
    obtain ⟨rfl, hs⟩ := hs
    cases m with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hs
      exact Or.inr (Or.inl ⟨hp, hs.1.symm, hs.2⟩)
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      exact Or.inr (Or.inr ⟨m, hp, hs⟩)

/-- Decompose two markings of an adjacent pair in the same list. The five
alternatives give exact contexts for rewriting in either order. -/
theorem compare_redex_decompositions
    {α : Type u} {u v u' v' : List α} {a b a' b' : α}
    (h : u ++ a :: b :: v = u' ++ a' :: b' :: v') :
    (u = u' ∧ a = a' ∧ b = b' ∧ v = v') ∨
    (u' = u ++ [a] ∧ a' = b ∧ v = b' :: v') ∨
    (u = u' ++ [a'] ∧ a = b' ∧ v' = b :: v) ∨
    (∃ m, u' = u ++ a :: b :: m ∧ v = m ++ a' :: b' :: v') ∨
    (∃ m, u = u' ++ a' :: b' :: m ∧ v' = m ++ a :: b :: v) := by
  rcases List.append_eq_append_iff.mp h with ⟨m, hp, hs⟩ | ⟨m, hp, hs⟩
  · rcases compare_redex_decompositions_forward hp hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases compare_redex_decompositions_forward hp hs with ⟨hu, ha, hb, hv⟩ | h | h
    · exact Or.inl ⟨hu.symm, ha.symm, hb.symm, hv.symm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Indexed form of `compare_redex_decompositions` for dependent case
analysis on proofs associated with the two marked pairs. -/
inductive RedexComparison {α : Type u} :
    List α → α → α → List α → List α → α → α → List α → Prop where
  | same (u : List α) (a b : α) (v : List α) :
      RedexComparison u a b v u a b v
  | overlapLeft (u : List α) (a b c : α) (v : List α) :
      RedexComparison u a b (c :: v) (u ++ [a]) b c v
  | overlapRight (u : List α) (a b c : α) (v : List α) :
      RedexComparison (u ++ [a]) b c v u a b (c :: v)
  | disjointLeft (u : List α) (a b : α) (m : List α) (c d : α) (v : List α) :
      RedexComparison u a b (m ++ c :: d :: v) (u ++ a :: b :: m) c d v
  | disjointRight (u : List α) (a b : α) (m : List α) (c d : α) (v : List α) :
      RedexComparison (u ++ a :: b :: m) c d v u a b (m ++ c :: d :: v)

theorem compare_redex_positions
    {α : Type u} {u v u' v' : List α} {a b a' b' : α}
    (h : u ++ a :: b :: v = u' ++ a' :: b' :: v') :
    RedexComparison u a b v u' a' b' v' := by
  rcases compare_redex_decompositions h with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact .same _ _ _ _
  · exact .overlapLeft _ _ _ _ _
  · exact .overlapRight _ _ _ _ _
  · exact .disjointLeft _ _ _ m _ _ _
  · exact .disjointRight _ _ _ m _ _ _

end DiffusionAlgebras
