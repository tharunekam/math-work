module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_0 : verifyChunk 0 3=true := by decide +kernel
private theorem chunk_3 : verifyChunk 3 3=true := by decide +kernel
private theorem chunk_6 : verifyChunk 6 3=true := by decide +kernel
private theorem chunk_9 : verifyChunk 9 3=true := by decide +kernel
private theorem chunk_12 : verifyChunk 12 3=true := by decide +kernel
private theorem chunk_15 : verifyChunk 15 3=true := by decide +kernel
private theorem chunk_18 : verifyChunk 18 3=true := by decide +kernel

theorem rows_0 (j : Nat) (lo : 0≤j) (hi : j<21) : rowScore j=(expected j:Int) := by
  by_cases h9 : j<9
  · by_cases h3 : j<3
    · exact chunk_at 0 3 chunk_0 j (by omega) (by omega)
    · by_cases h6 : j<6
      · exact chunk_at 3 3 chunk_3 j (by omega) (by omega)
      · exact chunk_at 6 3 chunk_6 j (by omega) (by omega)
  · by_cases h15 : j<15
    · by_cases h12 : j<12
      · exact chunk_at 9 3 chunk_9 j (by omega) (by omega)
      · exact chunk_at 12 3 chunk_12 j (by omega) (by omega)
    · by_cases h18 : j<18
      · exact chunk_at 15 3 chunk_15 j (by omega) (by omega)
      · exact chunk_at 18 3 chunk_18 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_0
