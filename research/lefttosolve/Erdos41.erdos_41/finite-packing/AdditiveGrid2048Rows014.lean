module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_14 : verifyChunk 14 2=true := by decide +kernel
private theorem step_16 : verifyChunk 16 2=true := by decide +kernel
private theorem step_18 : verifyChunk 18 2=true := by decide +kernel
private theorem step_20 : verifyChunk 20 2=true := by decide +kernel
private theorem step_22 : verifyChunk 22 2=true := by decide +kernel
private theorem step_24 : verifyChunk 24 2=true := by decide +kernel
private theorem step_26 : verifyChunk 26 2=true := by decide +kernel

theorem rows_14 (j : Nat) (lo : 14≤j) (hi : j<28) : rowScore j=(expected j:Int) := by
  by_cases h20 : j<20
  · by_cases h16 : j<16
    · exact chunk_at 14 2 step_14 j (by omega) (by omega)
    · by_cases h18 : j<18
      · exact chunk_at 16 2 step_16 j (by omega) (by omega)
      · exact chunk_at 18 2 step_18 j (by omega) (by omega)
  · by_cases h24 : j<24
    · by_cases h22 : j<22
      · exact chunk_at 20 2 step_20 j (by omega) (by omega)
      · exact chunk_at 22 2 step_22 j (by omega) (by omega)
    · by_cases h26 : j<26
      · exact chunk_at 24 2 step_24 j (by omega) (by omega)
      · exact chunk_at 26 2 step_26 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_14
