module

public import DiffusionAlgebras.WordReduction

/-! A context-compatible decreasing weight for the three-generator
extension in §5, with the additional replacement of 02 by 11. -/

public section

namespace DiffusionAlgebras

private def rank (i : Fin 3) : Nat :=
  if i.val = 2 then 4 else i.val + 1

private theorem rank_pos (i : Fin 3) : 0 < rank i := by
  unfold rank
  split <;> omega

private theorem rank_lt {a b : Fin 3} (h : a < b) : rank a < rank b := by
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at h
  unfold rank
  split <;> split <;> omega

private def rankSum : Word 3 → Nat
  | [] => 0
  | a :: tail => rank a + rankSum tail

private theorem rankSum_append (u v : Word 3) :
    rankSum (u ++ v) = rankSum u + rankSum v := by
  induction u with
  | nil => simp [rankSum]
  | cons a u ih =>
    simp only [List.cons_append, rankSum, ih, Nat.add_assoc]

/-- The sum of `(position + 1) * rank(letter)` over all positions. The ranks
of generators 0, 1 and 2 are respectively 1, 2 and 4. -/
def squareReductionWeight : Word 3 → Nat
  | [] => 0
  | a :: tail => rank a + rankSum tail + squareReductionWeight tail

/-- A decrease in weight is preserved when adjoining a prefix, provided
the replacement does not increase the sum of the ranks. -/
private theorem prefix_weight_lt (u : Word 3) {small large : Word 3}
    (hSum : rankSum small ≤ rankSum large)
    (hWeight : squareReductionWeight small < squareReductionWeight large) :
    squareReductionWeight (u ++ small) < squareReductionWeight (u ++ large) := by
  induction u with
  | nil => exact hWeight
  | cons a u ih =>
    simp only [List.cons_append, squareReductionWeight, rankSum_append]
    omega

private theorem erase_squareWeight_lt (u v : Word 3) (a : Fin 3) :
    squareReductionWeight (u ++ v) < squareReductionWeight (u ++ a :: v) := by
  apply prefix_weight_lt
  · simp only [rankSum]
    omega
  · simp only [squareReductionWeight]
    have ha := rank_pos a
    omega

/-- Every ordinary rewrite summand decreases the extended weight. -/
theorem SupportStep.squareWeight_lt {w w' : Word 3} (h : SupportStep w w') :
    squareReductionWeight w' < squareReductionWeight w := by
  cases h with
  | @swap u v a b hab =>
    apply prefix_weight_lt
    · simp only [rankSum]
      omega
    · simp only [squareReductionWeight, rankSum]
      have hRank := rank_lt hab
      omega
  | @keepFirst u v a b _ =>
    simpa only [List.append_assoc, List.singleton_append] using
      erase_squareWeight_lt (u ++ [a]) v b
  | @keepSecond u v a b _ => exact erase_squareWeight_lt u (b :: v) a

/-- The extra square summand replaces 02 by 11 inside any word context and
strictly decreases the extended weight. -/
theorem squareReplacement_weight_lt (u v : Word 3) :
    squareReductionWeight (u ++ (1 : Fin 3) :: 1 :: v) <
      squareReductionWeight (u ++ (0 : Fin 3) :: 2 :: v) := by
  have h0 : rank 0 = 1 := by decide
  have h1 : rank 1 = 2 := by decide
  have h2 : rank 2 = 4 := by decide
  apply prefix_weight_lt
  · simp only [rankSum, h0, h1, h2]
    omega
  · simp only [squareReductionWeight, rankSum, h0, h1, h2]
    omega

/-- Support of the extended rewrite rules. The orientation is from the
original word to a term of the replacement. -/
inductive SquareSupportStep : Word 3 → Word 3 → Prop where
  | ordinary {w w' : Word 3} : SupportStep w w' → SquareSupportStep w w'
  | square (u v : Word 3) :
      SquareSupportStep (u ++ (0 : Fin 3) :: 2 :: v) (u ++ (1 : Fin 3) :: 1 :: v)

theorem SquareSupportStep.weight_lt {w w' : Word 3} (h : SquareSupportStep w w') :
    squareReductionWeight w' < squareReductionWeight w := by
  cases h with
  | ordinary h => exact h.squareWeight_lt
  | square u v => exact squareReplacement_weight_lt u v

/-- Termination of every support branch, including the extra square term. -/
theorem squareSupportStep_wellFounded :
    WellFounded (fun w' w : Word 3 => SquareSupportStep w w') :=
  Subrelation.wf (fun h => SquareSupportStep.weight_lt h) (measure squareReductionWeight).wf

end DiffusionAlgebras
