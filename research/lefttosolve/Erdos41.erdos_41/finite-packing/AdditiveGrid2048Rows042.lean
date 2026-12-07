module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_42 : verifyChunk 42 2=true := by decide +kernel
private theorem step_44 : verifyChunk 44 2=true := by decide +kernel
private theorem step_46 : verifyChunk 46 2=true := by decide +kernel
private theorem step_48 : verifyChunk 48 2=true := by decide +kernel
private theorem step_50 : verifyChunk 50 2=true := by decide +kernel
private theorem step_52 : verifyChunk 52 2=true := by decide +kernel
private theorem step_54 : verifyChunk 54 2=true := by decide +kernel

theorem rows_42 (j : Nat) (lo : 42≤j) (hi : j<56) : rowScore j=(expected j:Int) := by
  by_cases h48 : j<48
  · by_cases h44 : j<44
    · exact chunk_at 42 2 step_42 j (by omega) (by omega)
    · by_cases h46 : j<46
      · exact chunk_at 44 2 step_44 j (by omega) (by omega)
      · exact chunk_at 46 2 step_46 j (by omega) (by omega)
  · by_cases h52 : j<52
    · by_cases h50 : j<50
      · exact chunk_at 48 2 step_48 j (by omega) (by omega)
      · exact chunk_at 50 2 step_50 j (by omega) (by omega)
    · by_cases h54 : j<54
      · exact chunk_at 52 2 step_52 j (by omega) (by omega)
      · exact chunk_at 54 2 step_54 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_42
