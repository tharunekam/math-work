module
prelude
public import RoundedUnitGridData

@[expose] public section
namespace Erdos41.RoundedUnitGridData
set_option maxRecDepth 16384
set_option maxHeartbeats 100000000

private theorem chunk_105 : verifyChunk 105 3=true := by decide +kernel
private theorem chunk_108 : verifyChunk 108 3=true := by decide +kernel
private theorem chunk_111 : verifyChunk 111 3=true := by decide +kernel
private theorem chunk_114 : verifyChunk 114 3=true := by decide +kernel
private theorem chunk_117 : verifyChunk 117 3=true := by decide +kernel
private theorem chunk_120 : verifyChunk 120 3=true := by decide +kernel
private theorem chunk_123 : verifyChunk 123 3=true := by decide +kernel

theorem rows_105 (j : Nat) (lo : 105≤j) (hi : j<126) : rowScore j=(expected j:Int) := by
  by_cases h114 : j<114
  · by_cases h108 : j<108
    · exact chunk_at 105 3 chunk_105 j (by omega) (by omega)
    · by_cases h111 : j<111
      · exact chunk_at 108 3 chunk_108 j (by omega) (by omega)
      · exact chunk_at 111 3 chunk_111 j (by omega) (by omega)
  · by_cases h120 : j<120
    · by_cases h117 : j<117
      · exact chunk_at 114 3 chunk_114 j (by omega) (by omega)
      · exact chunk_at 117 3 chunk_117 j (by omega) (by omega)
    · by_cases h123 : j<123
      · exact chunk_at 120 3 chunk_120 j (by omega) (by omega)
      · exact chunk_at 123 3 chunk_123 j (by omega) (by omega)

end Erdos41.RoundedUnitGridData
#print axioms Erdos41.RoundedUnitGridData.rows_105
