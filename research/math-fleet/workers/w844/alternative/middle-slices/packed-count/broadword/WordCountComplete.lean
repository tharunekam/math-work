module
public import WordRankWindow
public import ByteWordCount
public import WordMaskFast

@[expose] public section
namespace W844.PackedWordLanes
open W844.PrefixPlaneSums

private theorem rank_mod (x n k : Nat) (small : k ≤ n) :
    rank (x%2^n) k = rank x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := by omega
    simp [rank, ih (by omega), Nat.testBit_mod_two_pow, lt]

/-- Exact unrestricted-data popcount below a 65,535-bit window.
Its computation uses eight fixed-field masks and one shared word-of-ones. -/
theorem packedChunk_eq (x width : Nat) (bounded : width < 65535) :
    packedChunk x width = rank x width := by
  by_cases zero : width=0
  · subst width
    simp [packedChunk, rank]
  · have equal := packed_rank all_words width (x%2^width) bounded (Nat.mod_lt _ (Nat.two_pow_pos _))
    simp only [collectWide, repeat_ones] at equal
    simp only [packedChunk, if_neg zero, Nat.and_two_pow_sub_one_eq_mod]
    exact equal.trans (rank_mod x width width (Nat.le_refl _))

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.packedChunk_eq
