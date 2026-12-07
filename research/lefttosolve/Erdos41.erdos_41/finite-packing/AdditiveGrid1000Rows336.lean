module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_336 : verifyChunk 336 1=true := by decide +kernel
private theorem step_337 : verifyChunk 337 1=true := by decide +kernel
private theorem step_338 : verifyChunk 338 1=true := by decide +kernel
private theorem step_339 : verifyChunk 339 1=true := by decide +kernel
private theorem step_340 : verifyChunk 340 1=true := by decide +kernel
private theorem step_341 : verifyChunk 341 1=true := by decide +kernel
private theorem step_342 : verifyChunk 342 1=true := by decide +kernel
private theorem step_343 : verifyChunk 343 1=true := by decide +kernel
private theorem step_344 : verifyChunk 344 1=true := by decide +kernel
private theorem step_345 : verifyChunk 345 1=true := by decide +kernel
private theorem step_346 : verifyChunk 346 1=true := by decide +kernel
private theorem step_347 : verifyChunk 347 1=true := by decide +kernel
private theorem step_348 : verifyChunk 348 1=true := by decide +kernel
private theorem step_349 : verifyChunk 349 1=true := by decide +kernel

theorem rows_336 (j : Nat) (lo : 336≤j) (hi : j<350) : rowScore j=(expected j:Int) := by
  by_cases h343 : j<343
  · by_cases h339 : j<339
    · by_cases h337 : j<337
      · exact chunk_at 336 1 step_336 j (by omega) (by omega)
      · by_cases h338 : j<338
        · exact chunk_at 337 1 step_337 j (by omega) (by omega)
        · exact chunk_at 338 1 step_338 j (by omega) (by omega)
    · by_cases h341 : j<341
      · by_cases h340 : j<340
        · exact chunk_at 339 1 step_339 j (by omega) (by omega)
        · exact chunk_at 340 1 step_340 j (by omega) (by omega)
      · by_cases h342 : j<342
        · exact chunk_at 341 1 step_341 j (by omega) (by omega)
        · exact chunk_at 342 1 step_342 j (by omega) (by omega)
  · by_cases h346 : j<346
    · by_cases h344 : j<344
      · exact chunk_at 343 1 step_343 j (by omega) (by omega)
      · by_cases h345 : j<345
        · exact chunk_at 344 1 step_344 j (by omega) (by omega)
        · exact chunk_at 345 1 step_345 j (by omega) (by omega)
    · by_cases h348 : j<348
      · by_cases h347 : j<347
        · exact chunk_at 346 1 step_346 j (by omega) (by omega)
        · exact chunk_at 347 1 step_347 j (by omega) (by omega)
      · by_cases h349 : j<349
        · exact chunk_at 348 1 step_348 j (by omega) (by omega)
        · exact chunk_at 349 1 step_349 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_336
