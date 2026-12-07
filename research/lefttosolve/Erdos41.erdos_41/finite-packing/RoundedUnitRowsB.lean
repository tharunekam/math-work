module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_21 : verifyChunk 21 3=true := by decide +kernel
private theorem chunk_24 : verifyChunk 24 3=true := by decide +kernel
private theorem chunk_27 : verifyChunk 27 3=true := by decide +kernel
private theorem chunk_30 : verifyChunk 30 3=true := by decide +kernel
private theorem chunk_33 : verifyChunk 33 3=true := by decide +kernel
private theorem chunk_36 : verifyChunk 36 3=true := by decide +kernel
private theorem chunk_39 : verifyChunk 39 3=true := by decide +kernel

theorem rows_21 (j : Nat) (lo : 21≤j) (hi : j<42) : rowScore j=(expected j:Int) := by
  by_cases h30 : j<30
  · by_cases h24 : j<24
    · exact chunk_at 21 3 chunk_21 j (by omega) (by omega)
    · by_cases h27 : j<27
      · exact chunk_at 24 3 chunk_24 j (by omega) (by omega)
      · exact chunk_at 27 3 chunk_27 j (by omega) (by omega)
  · by_cases h36 : j<36
    · by_cases h33 : j<33
      · exact chunk_at 30 3 chunk_30 j (by omega) (by omega)
      · exact chunk_at 33 3 chunk_33 j (by omega) (by omega)
    · by_cases h39 : j<39
      · exact chunk_at 36 3 chunk_36 j (by omega) (by omega)
      · exact chunk_at 39 3 chunk_39 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_21
