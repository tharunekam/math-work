module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_28 : verifyChunk 28 2=true := by decide +kernel
private theorem step_30 : verifyChunk 30 2=true := by decide +kernel
private theorem step_32 : verifyChunk 32 2=true := by decide +kernel
private theorem step_34 : verifyChunk 34 2=true := by decide +kernel
private theorem step_36 : verifyChunk 36 2=true := by decide +kernel
private theorem step_38 : verifyChunk 38 2=true := by decide +kernel
private theorem step_40 : verifyChunk 40 2=true := by decide +kernel

theorem rows_28 (j : Nat) (lo : 28≤j) (hi : j<42) : rowScore j=(expected j:Int) := by
  by_cases h34 : j<34
  · by_cases h30 : j<30
    · exact chunk_at 28 2 step_28 j (by omega) (by omega)
    · by_cases h32 : j<32
      · exact chunk_at 30 2 step_30 j (by omega) (by omega)
      · exact chunk_at 32 2 step_32 j (by omega) (by omega)
  · by_cases h38 : j<38
    · by_cases h36 : j<36
      · exact chunk_at 34 2 step_34 j (by omega) (by omega)
      · exact chunk_at 36 2 step_36 j (by omega) (by omega)
    · by_cases h40 : j<40
      · exact chunk_at 38 2 step_38 j (by omega) (by omega)
      · exact chunk_at 40 2 step_40 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_28
