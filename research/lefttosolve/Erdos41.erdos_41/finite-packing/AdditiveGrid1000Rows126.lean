module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_126 : verifyChunk 126 1=true := by decide +kernel
private theorem step_127 : verifyChunk 127 1=true := by decide +kernel
private theorem step_128 : verifyChunk 128 1=true := by decide +kernel
private theorem step_129 : verifyChunk 129 1=true := by decide +kernel
private theorem step_130 : verifyChunk 130 1=true := by decide +kernel
private theorem step_131 : verifyChunk 131 1=true := by decide +kernel
private theorem step_132 : verifyChunk 132 1=true := by decide +kernel
private theorem step_133 : verifyChunk 133 1=true := by decide +kernel
private theorem step_134 : verifyChunk 134 1=true := by decide +kernel
private theorem step_135 : verifyChunk 135 1=true := by decide +kernel
private theorem step_136 : verifyChunk 136 1=true := by decide +kernel
private theorem step_137 : verifyChunk 137 1=true := by decide +kernel
private theorem step_138 : verifyChunk 138 1=true := by decide +kernel
private theorem step_139 : verifyChunk 139 1=true := by decide +kernel

theorem rows_126 (j : Nat) (lo : 126≤j) (hi : j<140) : rowScore j=(expected j:Int) := by
  by_cases h133 : j<133
  · by_cases h129 : j<129
    · by_cases h127 : j<127
      · exact chunk_at 126 1 step_126 j (by omega) (by omega)
      · by_cases h128 : j<128
        · exact chunk_at 127 1 step_127 j (by omega) (by omega)
        · exact chunk_at 128 1 step_128 j (by omega) (by omega)
    · by_cases h131 : j<131
      · by_cases h130 : j<130
        · exact chunk_at 129 1 step_129 j (by omega) (by omega)
        · exact chunk_at 130 1 step_130 j (by omega) (by omega)
      · by_cases h132 : j<132
        · exact chunk_at 131 1 step_131 j (by omega) (by omega)
        · exact chunk_at 132 1 step_132 j (by omega) (by omega)
  · by_cases h136 : j<136
    · by_cases h134 : j<134
      · exact chunk_at 133 1 step_133 j (by omega) (by omega)
      · by_cases h135 : j<135
        · exact chunk_at 134 1 step_134 j (by omega) (by omega)
        · exact chunk_at 135 1 step_135 j (by omega) (by omega)
    · by_cases h138 : j<138
      · by_cases h137 : j<137
        · exact chunk_at 136 1 step_136 j (by omega) (by omega)
        · exact chunk_at 137 1 step_137 j (by omega) (by omega)
      · by_cases h139 : j<139
        · exact chunk_at 138 1 step_138 j (by omega) (by omega)
        · exact chunk_at 139 1 step_139 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_126
