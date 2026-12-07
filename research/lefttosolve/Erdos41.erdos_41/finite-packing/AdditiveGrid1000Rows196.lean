module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_196 : verifyChunk 196 1=true := by decide +kernel
private theorem step_197 : verifyChunk 197 1=true := by decide +kernel
private theorem step_198 : verifyChunk 198 1=true := by decide +kernel
private theorem step_199 : verifyChunk 199 1=true := by decide +kernel
private theorem step_200 : verifyChunk 200 1=true := by decide +kernel
private theorem step_201 : verifyChunk 201 1=true := by decide +kernel
private theorem step_202 : verifyChunk 202 1=true := by decide +kernel
private theorem step_203 : verifyChunk 203 1=true := by decide +kernel
private theorem step_204 : verifyChunk 204 1=true := by decide +kernel
private theorem step_205 : verifyChunk 205 1=true := by decide +kernel
private theorem step_206 : verifyChunk 206 1=true := by decide +kernel
private theorem step_207 : verifyChunk 207 1=true := by decide +kernel
private theorem step_208 : verifyChunk 208 1=true := by decide +kernel
private theorem step_209 : verifyChunk 209 1=true := by decide +kernel

theorem rows_196 (j : Nat) (lo : 196≤j) (hi : j<210) : rowScore j=(expected j:Int) := by
  by_cases h203 : j<203
  · by_cases h199 : j<199
    · by_cases h197 : j<197
      · exact chunk_at 196 1 step_196 j (by omega) (by omega)
      · by_cases h198 : j<198
        · exact chunk_at 197 1 step_197 j (by omega) (by omega)
        · exact chunk_at 198 1 step_198 j (by omega) (by omega)
    · by_cases h201 : j<201
      · by_cases h200 : j<200
        · exact chunk_at 199 1 step_199 j (by omega) (by omega)
        · exact chunk_at 200 1 step_200 j (by omega) (by omega)
      · by_cases h202 : j<202
        · exact chunk_at 201 1 step_201 j (by omega) (by omega)
        · exact chunk_at 202 1 step_202 j (by omega) (by omega)
  · by_cases h206 : j<206
    · by_cases h204 : j<204
      · exact chunk_at 203 1 step_203 j (by omega) (by omega)
      · by_cases h205 : j<205
        · exact chunk_at 204 1 step_204 j (by omega) (by omega)
        · exact chunk_at 205 1 step_205 j (by omega) (by omega)
    · by_cases h208 : j<208
      · by_cases h207 : j<207
        · exact chunk_at 206 1 step_206 j (by omega) (by omega)
        · exact chunk_at 207 1 step_207 j (by omega) (by omega)
      · by_cases h209 : j<209
        · exact chunk_at 208 1 step_208 j (by omega) (by omega)
        · exact chunk_at 209 1 step_209 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_196
