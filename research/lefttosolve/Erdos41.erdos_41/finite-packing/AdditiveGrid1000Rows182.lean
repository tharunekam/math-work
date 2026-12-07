module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_182 : verifyChunk 182 1=true := by decide +kernel
private theorem step_183 : verifyChunk 183 1=true := by decide +kernel
private theorem step_184 : verifyChunk 184 1=true := by decide +kernel
private theorem step_185 : verifyChunk 185 1=true := by decide +kernel
private theorem step_186 : verifyChunk 186 1=true := by decide +kernel
private theorem step_187 : verifyChunk 187 1=true := by decide +kernel
private theorem step_188 : verifyChunk 188 1=true := by decide +kernel
private theorem step_189 : verifyChunk 189 1=true := by decide +kernel
private theorem step_190 : verifyChunk 190 1=true := by decide +kernel
private theorem step_191 : verifyChunk 191 1=true := by decide +kernel
private theorem step_192 : verifyChunk 192 1=true := by decide +kernel
private theorem step_193 : verifyChunk 193 1=true := by decide +kernel
private theorem step_194 : verifyChunk 194 1=true := by decide +kernel
private theorem step_195 : verifyChunk 195 1=true := by decide +kernel

theorem rows_182 (j : Nat) (lo : 182≤j) (hi : j<196) : rowScore j=(expected j:Int) := by
  by_cases h189 : j<189
  · by_cases h185 : j<185
    · by_cases h183 : j<183
      · exact chunk_at 182 1 step_182 j (by omega) (by omega)
      · by_cases h184 : j<184
        · exact chunk_at 183 1 step_183 j (by omega) (by omega)
        · exact chunk_at 184 1 step_184 j (by omega) (by omega)
    · by_cases h187 : j<187
      · by_cases h186 : j<186
        · exact chunk_at 185 1 step_185 j (by omega) (by omega)
        · exact chunk_at 186 1 step_186 j (by omega) (by omega)
      · by_cases h188 : j<188
        · exact chunk_at 187 1 step_187 j (by omega) (by omega)
        · exact chunk_at 188 1 step_188 j (by omega) (by omega)
  · by_cases h192 : j<192
    · by_cases h190 : j<190
      · exact chunk_at 189 1 step_189 j (by omega) (by omega)
      · by_cases h191 : j<191
        · exact chunk_at 190 1 step_190 j (by omega) (by omega)
        · exact chunk_at 191 1 step_191 j (by omega) (by omega)
    · by_cases h194 : j<194
      · by_cases h193 : j<193
        · exact chunk_at 192 1 step_192 j (by omega) (by omega)
        · exact chunk_at 193 1 step_193 j (by omega) (by omega)
      · by_cases h195 : j<195
        · exact chunk_at 194 1 step_194 j (by omega) (by omega)
        · exact chunk_at 195 1 step_195 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_182
