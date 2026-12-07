module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_126 : verifyChunk 126 3=true := by decide +kernel
private theorem chunk_129 : verifyChunk 129 3=true := by decide +kernel
private theorem chunk_132 : verifyChunk 132 1=true := by decide +kernel

theorem rows_126 (j : Nat) (lo : 126≤j) (hi : j<133) : rowScore j=(expected j:Int) := by
  by_cases h129 : j<129
  · exact chunk_at 126 3 chunk_126 j (by omega) (by omega)
  · by_cases h132 : j<132
    · exact chunk_at 129 3 chunk_129 j (by omega) (by omega)
    · exact chunk_at 132 1 chunk_132 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_126
