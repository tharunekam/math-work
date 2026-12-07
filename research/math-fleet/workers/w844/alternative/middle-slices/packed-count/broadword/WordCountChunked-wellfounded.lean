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

/-- Each word sum is below 65,535. Consecutive windows cover any requested width. -/
def packedCount (mask width : Nat) : Nat :=
  if _small : width ≤ 65520 then packedChunk mask width
  else packedChunk mask 65520 + packedCount (mask >>> 65520) (width - 65520)
termination_by width
decreasing_by omega

theorem packedCount_eq (mask width : Nat) : packedCount mask width = rank mask width := by
  rw [packedCount]
  split
  · rename_i small
    exact packedChunk_eq mask width (by omega)
  · rename_i large
    rw [packedChunk_eq _ _ (by decide), packedCount_eq (mask >>> 65520) (width - 65520)]
    have transport := rank_split mask 65520 (width - 65520)
    have shape : 65520 + (width - 65520) = width := by omega
    rw [shape] at transport
    exact transport.symm
termination_by width
  
decreasing_by omega

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.packedCount_eq
