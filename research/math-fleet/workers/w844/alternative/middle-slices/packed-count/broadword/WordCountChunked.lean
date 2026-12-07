module
public import WordCountComplete

@[expose] public section
namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem rank_split (mask left right : Nat) :
    rank mask (left + right) = rank mask left + rank (mask >>> left) right := by
  induction right with
  | zero => simp [rank]
  | succ right ih =>
    change rank mask (left + right) + (mask.testBit (left + right)).toNat =
      rank mask left + (rank (mask >>> left) right + ((mask >>> left).testBit right).toNat)
    rw [ih, Nat.testBit_shiftRight, Nat.add_assoc]

/-- A structural fuel bound counts the consecutive word-sized windows. -/
def countBlocks : Nat → Nat → Nat → Nat
  | 0, mask, width => packedChunk mask width
  | fuel + 1, mask, width =>
    if width ≤ 65520 then packedChunk mask width
    else packedChunk mask 65520 + countBlocks fuel (mask >>> 65520) (width - 65520)

private theorem countBlocks_eq (fuel mask width : Nat)
    (capacity : width ≤ 65520 * (fuel + 1)) :
    countBlocks fuel mask width = rank mask width := by
  induction fuel generalizing mask width with
  | zero => exact packedChunk_eq mask width (by omega)
  | succ fuel ih =>
    rw [countBlocks]
    split
    · rename_i small
      exact packedChunk_eq mask width (by omega)
    · rename_i large
      rw [packedChunk_eq _ _ (by decide), ih _ _ (by omega)]
      have transport := rank_split mask 65520 (width - 65520)
      have shape : 65520 + (width - 65520) = width := by omega
      rw [shape] at transport
      exact transport.symm

/-- Every requested width uses only its quotient number of 65,520-bit windows. -/
def packedCount (mask width : Nat) : Nat := countBlocks (width / 65520) mask width

theorem packedCount_eq (mask width : Nat) : packedCount mask width = rank mask width :=
  countBlocks_eq (width / 65520) mask width (by omega)

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.packedCount_eq
