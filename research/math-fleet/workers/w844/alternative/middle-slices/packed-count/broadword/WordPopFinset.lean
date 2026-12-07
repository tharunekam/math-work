module
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import WordCountComplete

@[expose] public section
namespace W844.PackedWordLanes
open Finset

theorem rank_eq_count (mask n : ℕ) :
    W844.PrefixPlaneSums.rank mask n =
      ((range n).filter (fun i => mask.testBit i)).card := by
  induction n with
  | zero => simp [W844.PrefixPlaneSums.rank]
  | succ n ih =>
    change W844.PrefixPlaneSums.rank mask n + (mask.testBit n).toNat = _
    rw [ih]
    simp only [Finset.card_filter, Finset.sum_range_succ]
    cases mask.testBit n <;> rfl

theorem packed_eq_count (mask n : ℕ) (width : n < 65535) :
    packedChunk mask n = ((range n).filter (fun i => mask.testBit i)).card :=
  (packedChunk_eq mask n width).trans (rank_eq_count mask n)

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.rank_eq_count
#print axioms W844.PackedWordLanes.packed_eq_count
