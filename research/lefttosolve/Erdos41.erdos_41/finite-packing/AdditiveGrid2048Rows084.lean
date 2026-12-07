module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_84 : verifyChunk 84 2=true := by decide +kernel
private theorem step_86 : verifyChunk 86 2=true := by decide +kernel
private theorem step_88 : verifyChunk 88 2=true := by decide +kernel
private theorem step_90 : verifyChunk 90 2=true := by decide +kernel
private theorem step_92 : verifyChunk 92 2=true := by decide +kernel
private theorem step_94 : verifyChunk 94 2=true := by decide +kernel
private theorem step_96 : verifyChunk 96 2=true := by decide +kernel

theorem rows_84 (j : Nat) (lo : 84≤j) (hi : j<98) : rowScore j=(expected j:Int) := by
  by_cases h90 : j<90
  · by_cases h86 : j<86
    · exact chunk_at 84 2 step_84 j (by omega) (by omega)
    · by_cases h88 : j<88
      · exact chunk_at 86 2 step_86 j (by omega) (by omega)
      · exact chunk_at 88 2 step_88 j (by omega) (by omega)
  · by_cases h94 : j<94
    · by_cases h92 : j<92
      · exact chunk_at 90 2 step_90 j (by omega) (by omega)
      · exact chunk_at 92 2 step_92 j (by omega) (by omega)
    · by_cases h96 : j<96
      · exact chunk_at 94 2 step_94 j (by omega) (by omega)
      · exact chunk_at 96 2 step_96 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_84
