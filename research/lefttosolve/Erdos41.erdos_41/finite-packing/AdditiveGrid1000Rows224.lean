module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_224 : verifyChunk 224 1=true := by decide +kernel
private theorem step_225 : verifyChunk 225 1=true := by decide +kernel
private theorem step_226 : verifyChunk 226 1=true := by decide +kernel
private theorem step_227 : verifyChunk 227 1=true := by decide +kernel
private theorem step_228 : verifyChunk 228 1=true := by decide +kernel
private theorem step_229 : verifyChunk 229 1=true := by decide +kernel
private theorem step_230 : verifyChunk 230 1=true := by decide +kernel
private theorem step_231 : verifyChunk 231 1=true := by decide +kernel
private theorem step_232 : verifyChunk 232 1=true := by decide +kernel
private theorem step_233 : verifyChunk 233 1=true := by decide +kernel
private theorem step_234 : verifyChunk 234 1=true := by decide +kernel
private theorem step_235 : verifyChunk 235 1=true := by decide +kernel
private theorem step_236 : verifyChunk 236 1=true := by decide +kernel
private theorem step_237 : verifyChunk 237 1=true := by decide +kernel

theorem rows_224 (j : Nat) (lo : 224≤j) (hi : j<238) : rowScore j=(expected j:Int) := by
  by_cases h231 : j<231
  · by_cases h227 : j<227
    · by_cases h225 : j<225
      · exact chunk_at 224 1 step_224 j (by omega) (by omega)
      · by_cases h226 : j<226
        · exact chunk_at 225 1 step_225 j (by omega) (by omega)
        · exact chunk_at 226 1 step_226 j (by omega) (by omega)
    · by_cases h229 : j<229
      · by_cases h228 : j<228
        · exact chunk_at 227 1 step_227 j (by omega) (by omega)
        · exact chunk_at 228 1 step_228 j (by omega) (by omega)
      · by_cases h230 : j<230
        · exact chunk_at 229 1 step_229 j (by omega) (by omega)
        · exact chunk_at 230 1 step_230 j (by omega) (by omega)
  · by_cases h234 : j<234
    · by_cases h232 : j<232
      · exact chunk_at 231 1 step_231 j (by omega) (by omega)
      · by_cases h233 : j<233
        · exact chunk_at 232 1 step_232 j (by omega) (by omega)
        · exact chunk_at 233 1 step_233 j (by omega) (by omega)
    · by_cases h236 : j<236
      · by_cases h235 : j<235
        · exact chunk_at 234 1 step_234 j (by omega) (by omega)
        · exact chunk_at 235 1 step_235 j (by omega) (by omega)
      · by_cases h237 : j<237
        · exact chunk_at 236 1 step_236 j (by omega) (by omega)
        · exact chunk_at 237 1 step_237 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_224
