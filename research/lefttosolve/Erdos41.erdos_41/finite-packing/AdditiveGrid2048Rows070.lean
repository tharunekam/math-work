module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_70 : verifyChunk 70 2=true := by decide +kernel
private theorem step_72 : verifyChunk 72 2=true := by decide +kernel
private theorem step_74 : verifyChunk 74 2=true := by decide +kernel
private theorem step_76 : verifyChunk 76 2=true := by decide +kernel
private theorem step_78 : verifyChunk 78 2=true := by decide +kernel
private theorem step_80 : verifyChunk 80 2=true := by decide +kernel
private theorem step_82 : verifyChunk 82 2=true := by decide +kernel

theorem rows_70 (j : Nat) (lo : 70≤j) (hi : j<84) : rowScore j=(expected j:Int) := by
  by_cases h76 : j<76
  · by_cases h72 : j<72
    · exact chunk_at 70 2 step_70 j (by omega) (by omega)
    · by_cases h74 : j<74
      · exact chunk_at 72 2 step_72 j (by omega) (by omega)
      · exact chunk_at 74 2 step_74 j (by omega) (by omega)
  · by_cases h80 : j<80
    · by_cases h78 : j<78
      · exact chunk_at 76 2 step_76 j (by omega) (by omega)
      · exact chunk_at 78 2 step_78 j (by omega) (by omega)
    · by_cases h82 : j<82
      · exact chunk_at 80 2 step_80 j (by omega) (by omega)
      · exact chunk_at 82 2 step_82 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_70
