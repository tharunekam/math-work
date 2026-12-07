module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_56 : verifyChunk 56 2=true := by decide +kernel
private theorem step_58 : verifyChunk 58 2=true := by decide +kernel
private theorem step_60 : verifyChunk 60 2=true := by decide +kernel
private theorem step_62 : verifyChunk 62 2=true := by decide +kernel
private theorem step_64 : verifyChunk 64 2=true := by decide +kernel
private theorem step_66 : verifyChunk 66 2=true := by decide +kernel
private theorem step_68 : verifyChunk 68 2=true := by decide +kernel

theorem rows_56 (j : Nat) (lo : 56≤j) (hi : j<70) : rowScore j=(expected j:Int) := by
  by_cases h62 : j<62
  · by_cases h58 : j<58
    · exact chunk_at 56 2 step_56 j (by omega) (by omega)
    · by_cases h60 : j<60
      · exact chunk_at 58 2 step_58 j (by omega) (by omega)
      · exact chunk_at 60 2 step_60 j (by omega) (by omega)
  · by_cases h66 : j<66
    · by_cases h64 : j<64
      · exact chunk_at 62 2 step_62 j (by omega) (by omega)
      · exact chunk_at 64 2 step_64 j (by omega) (by omega)
    · by_cases h68 : j<68
      · exact chunk_at 66 2 step_66 j (by omega) (by omega)
      · exact chunk_at 68 2 step_68 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_56
