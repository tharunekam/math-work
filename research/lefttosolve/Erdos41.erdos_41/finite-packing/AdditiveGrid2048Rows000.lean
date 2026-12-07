module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_0 : verifyChunk 0 2=true := by decide +kernel
private theorem step_2 : verifyChunk 2 2=true := by decide +kernel
private theorem step_4 : verifyChunk 4 2=true := by decide +kernel
private theorem step_6 : verifyChunk 6 2=true := by decide +kernel
private theorem step_8 : verifyChunk 8 2=true := by decide +kernel
private theorem step_10 : verifyChunk 10 2=true := by decide +kernel
private theorem step_12 : verifyChunk 12 2=true := by decide +kernel

theorem rows_0 (j : Nat) (lo : 0≤j) (hi : j<14) : rowScore j=(expected j:Int) := by
  by_cases h6 : j<6
  · by_cases h2 : j<2
    · exact chunk_at 0 2 step_0 j (by omega) (by omega)
    · by_cases h4 : j<4
      · exact chunk_at 2 2 step_2 j (by omega) (by omega)
      · exact chunk_at 4 2 step_4 j (by omega) (by omega)
  · by_cases h10 : j<10
    · by_cases h8 : j<8
      · exact chunk_at 6 2 step_6 j (by omega) (by omega)
      · exact chunk_at 8 2 step_8 j (by omega) (by omega)
    · by_cases h12 : j<12
      · exact chunk_at 10 2 step_10 j (by omega) (by omega)
      · exact chunk_at 12 2 step_12 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_0
