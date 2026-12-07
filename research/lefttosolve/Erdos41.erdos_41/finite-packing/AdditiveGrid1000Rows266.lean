module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_266 : verifyChunk 266 1=true := by decide +kernel
private theorem step_267 : verifyChunk 267 1=true := by decide +kernel
private theorem step_268 : verifyChunk 268 1=true := by decide +kernel
private theorem step_269 : verifyChunk 269 1=true := by decide +kernel
private theorem step_270 : verifyChunk 270 1=true := by decide +kernel
private theorem step_271 : verifyChunk 271 1=true := by decide +kernel
private theorem step_272 : verifyChunk 272 1=true := by decide +kernel
private theorem step_273 : verifyChunk 273 1=true := by decide +kernel
private theorem step_274 : verifyChunk 274 1=true := by decide +kernel
private theorem step_275 : verifyChunk 275 1=true := by decide +kernel
private theorem step_276 : verifyChunk 276 1=true := by decide +kernel
private theorem step_277 : verifyChunk 277 1=true := by decide +kernel
private theorem step_278 : verifyChunk 278 1=true := by decide +kernel
private theorem step_279 : verifyChunk 279 1=true := by decide +kernel

theorem rows_266 (j : Nat) (lo : 266≤j) (hi : j<280) : rowScore j=(expected j:Int) := by
  by_cases h273 : j<273
  · by_cases h269 : j<269
    · by_cases h267 : j<267
      · exact chunk_at 266 1 step_266 j (by omega) (by omega)
      · by_cases h268 : j<268
        · exact chunk_at 267 1 step_267 j (by omega) (by omega)
        · exact chunk_at 268 1 step_268 j (by omega) (by omega)
    · by_cases h271 : j<271
      · by_cases h270 : j<270
        · exact chunk_at 269 1 step_269 j (by omega) (by omega)
        · exact chunk_at 270 1 step_270 j (by omega) (by omega)
      · by_cases h272 : j<272
        · exact chunk_at 271 1 step_271 j (by omega) (by omega)
        · exact chunk_at 272 1 step_272 j (by omega) (by omega)
  · by_cases h276 : j<276
    · by_cases h274 : j<274
      · exact chunk_at 273 1 step_273 j (by omega) (by omega)
      · by_cases h275 : j<275
        · exact chunk_at 274 1 step_274 j (by omega) (by omega)
        · exact chunk_at 275 1 step_275 j (by omega) (by omega)
    · by_cases h278 : j<278
      · by_cases h277 : j<277
        · exact chunk_at 276 1 step_276 j (by omega) (by omega)
        · exact chunk_at 277 1 step_277 j (by omega) (by omega)
      · by_cases h279 : j<279
        · exact chunk_at 278 1 step_278 j (by omega) (by omega)
        · exact chunk_at 279 1 step_279 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_266
