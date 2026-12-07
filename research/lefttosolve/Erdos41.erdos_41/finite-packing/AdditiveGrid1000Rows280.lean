module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_280 : verifyChunk 280 1=true := by decide +kernel
private theorem step_281 : verifyChunk 281 1=true := by decide +kernel
private theorem step_282 : verifyChunk 282 1=true := by decide +kernel
private theorem step_283 : verifyChunk 283 1=true := by decide +kernel
private theorem step_284 : verifyChunk 284 1=true := by decide +kernel
private theorem step_285 : verifyChunk 285 1=true := by decide +kernel
private theorem step_286 : verifyChunk 286 1=true := by decide +kernel
private theorem step_287 : verifyChunk 287 1=true := by decide +kernel
private theorem step_288 : verifyChunk 288 1=true := by decide +kernel
private theorem step_289 : verifyChunk 289 1=true := by decide +kernel
private theorem step_290 : verifyChunk 290 1=true := by decide +kernel
private theorem step_291 : verifyChunk 291 1=true := by decide +kernel
private theorem step_292 : verifyChunk 292 1=true := by decide +kernel
private theorem step_293 : verifyChunk 293 1=true := by decide +kernel

theorem rows_280 (j : Nat) (lo : 280≤j) (hi : j<294) : rowScore j=(expected j:Int) := by
  by_cases h287 : j<287
  · by_cases h283 : j<283
    · by_cases h281 : j<281
      · exact chunk_at 280 1 step_280 j (by omega) (by omega)
      · by_cases h282 : j<282
        · exact chunk_at 281 1 step_281 j (by omega) (by omega)
        · exact chunk_at 282 1 step_282 j (by omega) (by omega)
    · by_cases h285 : j<285
      · by_cases h284 : j<284
        · exact chunk_at 283 1 step_283 j (by omega) (by omega)
        · exact chunk_at 284 1 step_284 j (by omega) (by omega)
      · by_cases h286 : j<286
        · exact chunk_at 285 1 step_285 j (by omega) (by omega)
        · exact chunk_at 286 1 step_286 j (by omega) (by omega)
  · by_cases h290 : j<290
    · by_cases h288 : j<288
      · exact chunk_at 287 1 step_287 j (by omega) (by omega)
      · by_cases h289 : j<289
        · exact chunk_at 288 1 step_288 j (by omega) (by omega)
        · exact chunk_at 289 1 step_289 j (by omega) (by omega)
    · by_cases h292 : j<292
      · by_cases h291 : j<291
        · exact chunk_at 290 1 step_290 j (by omega) (by omega)
        · exact chunk_at 291 1 step_291 j (by omega) (by omega)
      · by_cases h293 : j<293
        · exact chunk_at 292 1 step_292 j (by omega) (by omega)
        · exact chunk_at 293 1 step_293 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_280
