module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_84 : verifyChunk 84 3=true := by decide +kernel
private theorem chunk_87 : verifyChunk 87 3=true := by decide +kernel
private theorem chunk_90 : verifyChunk 90 3=true := by decide +kernel
private theorem chunk_93 : verifyChunk 93 3=true := by decide +kernel
private theorem chunk_96 : verifyChunk 96 3=true := by decide +kernel
private theorem chunk_99 : verifyChunk 99 3=true := by decide +kernel
private theorem chunk_102 : verifyChunk 102 3=true := by decide +kernel

theorem rows_84 (j : Nat) (lo : 84≤j) (hi : j<105) : rowScore j=(expected j:Int) := by
  by_cases h93 : j<93
  · by_cases h87 : j<87
    · exact chunk_at 84 3 chunk_84 j (by omega) (by omega)
    · by_cases h90 : j<90
      · exact chunk_at 87 3 chunk_87 j (by omega) (by omega)
      · exact chunk_at 90 3 chunk_90 j (by omega) (by omega)
  · by_cases h99 : j<99
    · by_cases h96 : j<96
      · exact chunk_at 93 3 chunk_93 j (by omega) (by omega)
      · exact chunk_at 96 3 chunk_96 j (by omega) (by omega)
    · by_cases h102 : j<102
      · exact chunk_at 99 3 chunk_99 j (by omega) (by omega)
      · exact chunk_at 102 3 chunk_102 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_84
