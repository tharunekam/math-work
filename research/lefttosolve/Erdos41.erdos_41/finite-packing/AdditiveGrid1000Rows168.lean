module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_168 : verifyChunk 168 1=true := by decide +kernel
private theorem step_169 : verifyChunk 169 1=true := by decide +kernel
private theorem step_170 : verifyChunk 170 1=true := by decide +kernel
private theorem step_171 : verifyChunk 171 1=true := by decide +kernel
private theorem step_172 : verifyChunk 172 1=true := by decide +kernel
private theorem step_173 : verifyChunk 173 1=true := by decide +kernel
private theorem step_174 : verifyChunk 174 1=true := by decide +kernel
private theorem step_175 : verifyChunk 175 1=true := by decide +kernel
private theorem step_176 : verifyChunk 176 1=true := by decide +kernel
private theorem step_177 : verifyChunk 177 1=true := by decide +kernel
private theorem step_178 : verifyChunk 178 1=true := by decide +kernel
private theorem step_179 : verifyChunk 179 1=true := by decide +kernel
private theorem step_180 : verifyChunk 180 1=true := by decide +kernel
private theorem step_181 : verifyChunk 181 1=true := by decide +kernel

theorem rows_168 (j : Nat) (lo : 168≤j) (hi : j<182) : rowScore j=(expected j:Int) := by
  by_cases h175 : j<175
  · by_cases h171 : j<171
    · by_cases h169 : j<169
      · exact chunk_at 168 1 step_168 j (by omega) (by omega)
      · by_cases h170 : j<170
        · exact chunk_at 169 1 step_169 j (by omega) (by omega)
        · exact chunk_at 170 1 step_170 j (by omega) (by omega)
    · by_cases h173 : j<173
      · by_cases h172 : j<172
        · exact chunk_at 171 1 step_171 j (by omega) (by omega)
        · exact chunk_at 172 1 step_172 j (by omega) (by omega)
      · by_cases h174 : j<174
        · exact chunk_at 173 1 step_173 j (by omega) (by omega)
        · exact chunk_at 174 1 step_174 j (by omega) (by omega)
  · by_cases h178 : j<178
    · by_cases h176 : j<176
      · exact chunk_at 175 1 step_175 j (by omega) (by omega)
      · by_cases h177 : j<177
        · exact chunk_at 176 1 step_176 j (by omega) (by omega)
        · exact chunk_at 177 1 step_177 j (by omega) (by omega)
    · by_cases h180 : j<180
      · by_cases h179 : j<179
        · exact chunk_at 178 1 step_178 j (by omega) (by omega)
        · exact chunk_at 179 1 step_179 j (by omega) (by omega)
      · by_cases h181 : j<181
        · exact chunk_at 180 1 step_180 j (by omega) (by omega)
        · exact chunk_at 181 1 step_181 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_168
