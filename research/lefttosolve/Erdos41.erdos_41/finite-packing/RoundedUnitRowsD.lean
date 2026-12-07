module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_63 : verifyChunk 63 3=true := by decide +kernel
private theorem chunk_66 : verifyChunk 66 3=true := by decide +kernel
private theorem chunk_69 : verifyChunk 69 3=true := by decide +kernel
private theorem chunk_72 : verifyChunk 72 3=true := by decide +kernel
private theorem chunk_75 : verifyChunk 75 3=true := by decide +kernel
private theorem chunk_78 : verifyChunk 78 3=true := by decide +kernel
private theorem chunk_81 : verifyChunk 81 3=true := by decide +kernel

theorem rows_63 (j : Nat) (lo : 63≤j) (hi : j<84) : rowScore j=(expected j:Int) := by
  by_cases h72 : j<72
  · by_cases h66 : j<66
    · exact chunk_at 63 3 chunk_63 j (by omega) (by omega)
    · by_cases h69 : j<69
      · exact chunk_at 66 3 chunk_66 j (by omega) (by omega)
      · exact chunk_at 69 3 chunk_69 j (by omega) (by omega)
  · by_cases h78 : j<78
    · by_cases h75 : j<75
      · exact chunk_at 72 3 chunk_72 j (by omega) (by omega)
      · exact chunk_at 75 3 chunk_75 j (by omega) (by omega)
    · by_cases h81 : j<81
      · exact chunk_at 78 3 chunk_78 j (by omega) (by omega)
      · exact chunk_at 81 3 chunk_81 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_63
