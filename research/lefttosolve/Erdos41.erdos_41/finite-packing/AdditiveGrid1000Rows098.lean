module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_98 : verifyChunk 98 1=true := by decide +kernel
private theorem step_99 : verifyChunk 99 1=true := by decide +kernel
private theorem step_100 : verifyChunk 100 1=true := by decide +kernel
private theorem step_101 : verifyChunk 101 1=true := by decide +kernel
private theorem step_102 : verifyChunk 102 1=true := by decide +kernel
private theorem step_103 : verifyChunk 103 1=true := by decide +kernel
private theorem step_104 : verifyChunk 104 1=true := by decide +kernel
private theorem step_105 : verifyChunk 105 1=true := by decide +kernel
private theorem step_106 : verifyChunk 106 1=true := by decide +kernel
private theorem step_107 : verifyChunk 107 1=true := by decide +kernel
private theorem step_108 : verifyChunk 108 1=true := by decide +kernel
private theorem step_109 : verifyChunk 109 1=true := by decide +kernel
private theorem step_110 : verifyChunk 110 1=true := by decide +kernel
private theorem step_111 : verifyChunk 111 1=true := by decide +kernel

theorem rows_98 (j : Nat) (lo : 98≤j) (hi : j<112) : rowScore j=(expected j:Int) := by
  by_cases h105 : j<105
  · by_cases h101 : j<101
    · by_cases h99 : j<99
      · exact chunk_at 98 1 step_98 j (by omega) (by omega)
      · by_cases h100 : j<100
        · exact chunk_at 99 1 step_99 j (by omega) (by omega)
        · exact chunk_at 100 1 step_100 j (by omega) (by omega)
    · by_cases h103 : j<103
      · by_cases h102 : j<102
        · exact chunk_at 101 1 step_101 j (by omega) (by omega)
        · exact chunk_at 102 1 step_102 j (by omega) (by omega)
      · by_cases h104 : j<104
        · exact chunk_at 103 1 step_103 j (by omega) (by omega)
        · exact chunk_at 104 1 step_104 j (by omega) (by omega)
  · by_cases h108 : j<108
    · by_cases h106 : j<106
      · exact chunk_at 105 1 step_105 j (by omega) (by omega)
      · by_cases h107 : j<107
        · exact chunk_at 106 1 step_106 j (by omega) (by omega)
        · exact chunk_at 107 1 step_107 j (by omega) (by omega)
    · by_cases h110 : j<110
      · by_cases h109 : j<109
        · exact chunk_at 108 1 step_108 j (by omega) (by omega)
        · exact chunk_at 109 1 step_109 j (by omega) (by omega)
      · by_cases h111 : j<111
        · exact chunk_at 110 1 step_110 j (by omega) (by omega)
        · exact chunk_at 111 1 step_111 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_98
