module
prelude
public import AdditiveGrid2048Data

@[expose] public section
namespace Erdos41.AdditiveGrid2048Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_140 : verifyChunk 140 2=true := by decide +kernel
private theorem step_142 : verifyChunk 142 2=true := by decide +kernel
private theorem step_144 : verifyChunk 144 2=true := by decide +kernel
private theorem step_146 : verifyChunk 146 2=true := by decide +kernel
private theorem step_148 : verifyChunk 148 1=true := by decide +kernel

theorem rows_140 (j : Nat) (lo : 140≤j) (hi : j<149) : rowScore j=(expected j:Int) := by
  by_cases h144 : j<144
  · by_cases h142 : j<142
    · exact chunk_at 140 2 step_140 j (by omega) (by omega)
    · exact chunk_at 142 2 step_142 j (by omega) (by omega)
  · by_cases h146 : j<146
    · exact chunk_at 144 2 step_144 j (by omega) (by omega)
    · by_cases h148 : j<148
      · exact chunk_at 146 2 step_146 j (by omega) (by omega)
      · exact chunk_at 148 1 step_148 j (by omega) (by omega)

end Erdos41.AdditiveGrid2048Data
#print axioms Erdos41.AdditiveGrid2048Data.rows_140
