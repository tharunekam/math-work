module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_98 : verifyChunk 98 2=true := by decide +kernel
private theorem step_100 : verifyChunk 100 2=true := by decide +kernel
private theorem step_102 : verifyChunk 102 2=true := by decide +kernel
private theorem step_104 : verifyChunk 104 2=true := by decide +kernel
private theorem step_106 : verifyChunk 106 2=true := by decide +kernel
private theorem step_108 : verifyChunk 108 2=true := by decide +kernel
private theorem step_110 : verifyChunk 110 2=true := by decide +kernel

theorem rows_98 (j : Nat) (lo : 98≤j) (hi : j<112) : rowScore j=(expected j:Int) := by
  by_cases h104 : j<104
  · by_cases h100 : j<100
    · exact chunk_at 98 2 step_98 j (by omega) (by omega)
    · by_cases h102 : j<102
      · exact chunk_at 100 2 step_100 j (by omega) (by omega)
      · exact chunk_at 102 2 step_102 j (by omega) (by omega)
  · by_cases h108 : j<108
    · by_cases h106 : j<106
      · exact chunk_at 104 2 step_104 j (by omega) (by omega)
      · exact chunk_at 106 2 step_106 j (by omega) (by omega)
    · by_cases h110 : j<110
      · exact chunk_at 108 2 step_108 j (by omega) (by omega)
      · exact chunk_at 110 2 step_110 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_98
