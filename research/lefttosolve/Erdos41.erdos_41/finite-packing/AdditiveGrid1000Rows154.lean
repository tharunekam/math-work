module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_154 : verifyChunk 154 1=true := by decide +kernel
private theorem step_155 : verifyChunk 155 1=true := by decide +kernel
private theorem step_156 : verifyChunk 156 1=true := by decide +kernel
private theorem step_157 : verifyChunk 157 1=true := by decide +kernel
private theorem step_158 : verifyChunk 158 1=true := by decide +kernel
private theorem step_159 : verifyChunk 159 1=true := by decide +kernel
private theorem step_160 : verifyChunk 160 1=true := by decide +kernel
private theorem step_161 : verifyChunk 161 1=true := by decide +kernel
private theorem step_162 : verifyChunk 162 1=true := by decide +kernel
private theorem step_163 : verifyChunk 163 1=true := by decide +kernel
private theorem step_164 : verifyChunk 164 1=true := by decide +kernel
private theorem step_165 : verifyChunk 165 1=true := by decide +kernel
private theorem step_166 : verifyChunk 166 1=true := by decide +kernel
private theorem step_167 : verifyChunk 167 1=true := by decide +kernel

theorem rows_154 (j : Nat) (lo : 154≤j) (hi : j<168) : rowScore j=(expected j:Int) := by
  by_cases h161 : j<161
  · by_cases h157 : j<157
    · by_cases h155 : j<155
      · exact chunk_at 154 1 step_154 j (by omega) (by omega)
      · by_cases h156 : j<156
        · exact chunk_at 155 1 step_155 j (by omega) (by omega)
        · exact chunk_at 156 1 step_156 j (by omega) (by omega)
    · by_cases h159 : j<159
      · by_cases h158 : j<158
        · exact chunk_at 157 1 step_157 j (by omega) (by omega)
        · exact chunk_at 158 1 step_158 j (by omega) (by omega)
      · by_cases h160 : j<160
        · exact chunk_at 159 1 step_159 j (by omega) (by omega)
        · exact chunk_at 160 1 step_160 j (by omega) (by omega)
  · by_cases h164 : j<164
    · by_cases h162 : j<162
      · exact chunk_at 161 1 step_161 j (by omega) (by omega)
      · by_cases h163 : j<163
        · exact chunk_at 162 1 step_162 j (by omega) (by omega)
        · exact chunk_at 163 1 step_163 j (by omega) (by omega)
    · by_cases h166 : j<166
      · by_cases h165 : j<165
        · exact chunk_at 164 1 step_164 j (by omega) (by omega)
        · exact chunk_at 165 1 step_165 j (by omega) (by omega)
      · by_cases h167 : j<167
        · exact chunk_at 166 1 step_166 j (by omega) (by omega)
        · exact chunk_at 167 1 step_167 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_154
