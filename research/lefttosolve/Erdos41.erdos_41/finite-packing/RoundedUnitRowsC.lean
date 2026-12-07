module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_42 : verifyChunk 42 3=true := by decide +kernel
private theorem chunk_45 : verifyChunk 45 3=true := by decide +kernel
private theorem chunk_48 : verifyChunk 48 3=true := by decide +kernel
private theorem chunk_51 : verifyChunk 51 3=true := by decide +kernel
private theorem chunk_54 : verifyChunk 54 3=true := by decide +kernel
private theorem chunk_57 : verifyChunk 57 3=true := by decide +kernel
private theorem chunk_60 : verifyChunk 60 3=true := by decide +kernel

theorem rows_42 (j : Nat) (lo : 42≤j) (hi : j<63) : rowScore j=(expected j:Int) := by
  by_cases h51 : j<51
  · by_cases h45 : j<45
    · exact chunk_at 42 3 chunk_42 j (by omega) (by omega)
    · by_cases h48 : j<48
      · exact chunk_at 45 3 chunk_45 j (by omega) (by omega)
      · exact chunk_at 48 3 chunk_48 j (by omega) (by omega)
  · by_cases h57 : j<57
    · by_cases h54 : j<54
      · exact chunk_at 51 3 chunk_51 j (by omega) (by omega)
      · exact chunk_at 54 3 chunk_54 j (by omega) (by omega)
    · by_cases h60 : j<60
      · exact chunk_at 57 3 chunk_57 j (by omega) (by omega)
      · exact chunk_at 60 3 chunk_60 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_42
