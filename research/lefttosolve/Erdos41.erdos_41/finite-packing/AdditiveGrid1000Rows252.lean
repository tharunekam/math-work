module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_252 : verifyChunk 252 1=true := by decide +kernel
private theorem step_253 : verifyChunk 253 1=true := by decide +kernel
private theorem step_254 : verifyChunk 254 1=true := by decide +kernel
private theorem step_255 : verifyChunk 255 1=true := by decide +kernel
private theorem step_256 : verifyChunk 256 1=true := by decide +kernel
private theorem step_257 : verifyChunk 257 1=true := by decide +kernel
private theorem step_258 : verifyChunk 258 1=true := by decide +kernel
private theorem step_259 : verifyChunk 259 1=true := by decide +kernel
private theorem step_260 : verifyChunk 260 1=true := by decide +kernel
private theorem step_261 : verifyChunk 261 1=true := by decide +kernel
private theorem step_262 : verifyChunk 262 1=true := by decide +kernel
private theorem step_263 : verifyChunk 263 1=true := by decide +kernel
private theorem step_264 : verifyChunk 264 1=true := by decide +kernel
private theorem step_265 : verifyChunk 265 1=true := by decide +kernel

theorem rows_252 (j : Nat) (lo : 252≤j) (hi : j<266) : rowScore j=(expected j:Int) := by
  by_cases h259 : j<259
  · by_cases h255 : j<255
    · by_cases h253 : j<253
      · exact chunk_at 252 1 step_252 j (by omega) (by omega)
      · by_cases h254 : j<254
        · exact chunk_at 253 1 step_253 j (by omega) (by omega)
        · exact chunk_at 254 1 step_254 j (by omega) (by omega)
    · by_cases h257 : j<257
      · by_cases h256 : j<256
        · exact chunk_at 255 1 step_255 j (by omega) (by omega)
        · exact chunk_at 256 1 step_256 j (by omega) (by omega)
      · by_cases h258 : j<258
        · exact chunk_at 257 1 step_257 j (by omega) (by omega)
        · exact chunk_at 258 1 step_258 j (by omega) (by omega)
  · by_cases h262 : j<262
    · by_cases h260 : j<260
      · exact chunk_at 259 1 step_259 j (by omega) (by omega)
      · by_cases h261 : j<261
        · exact chunk_at 260 1 step_260 j (by omega) (by omega)
        · exact chunk_at 261 1 step_261 j (by omega) (by omega)
    · by_cases h264 : j<264
      · by_cases h263 : j<263
        · exact chunk_at 262 1 step_262 j (by omega) (by omega)
        · exact chunk_at 263 1 step_263 j (by omega) (by omega)
      · by_cases h265 : j<265
        · exact chunk_at 264 1 step_264 j (by omega) (by omega)
        · exact chunk_at 265 1 step_265 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_252
