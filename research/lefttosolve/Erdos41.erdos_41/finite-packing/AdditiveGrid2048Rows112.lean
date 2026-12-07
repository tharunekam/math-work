module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_112 : verifyChunk 112 2=true := by decide +kernel
private theorem step_114 : verifyChunk 114 2=true := by decide +kernel
private theorem step_116 : verifyChunk 116 2=true := by decide +kernel
private theorem step_118 : verifyChunk 118 2=true := by decide +kernel
private theorem step_120 : verifyChunk 120 2=true := by decide +kernel
private theorem step_122 : verifyChunk 122 2=true := by decide +kernel
private theorem step_124 : verifyChunk 124 2=true := by decide +kernel

theorem rows_112 (j : Nat) (lo : 112≤j) (hi : j<126) : rowScore j=(expected j:Int) := by
  by_cases h118 : j<118
  · by_cases h114 : j<114
    · exact chunk_at 112 2 step_112 j (by omega) (by omega)
    · by_cases h116 : j<116
      · exact chunk_at 114 2 step_114 j (by omega) (by omega)
      · exact chunk_at 116 2 step_116 j (by omega) (by omega)
  · by_cases h122 : j<122
    · by_cases h120 : j<120
      · exact chunk_at 118 2 step_118 j (by omega) (by omega)
      · exact chunk_at 120 2 step_120 j (by omega) (by omega)
    · by_cases h124 : j<124
      · exact chunk_at 122 2 step_122 j (by omega) (by omega)
      · exact chunk_at 124 2 step_124 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_112
