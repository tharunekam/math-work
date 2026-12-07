module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_364 : verifyChunk 364 1=true := by decide +kernel
private theorem step_365 : verifyChunk 365 1=true := by decide +kernel
private theorem step_366 : verifyChunk 366 1=true := by decide +kernel
private theorem step_367 : verifyChunk 367 1=true := by decide +kernel
private theorem step_368 : verifyChunk 368 1=true := by decide +kernel
private theorem step_369 : verifyChunk 369 1=true := by decide +kernel
private theorem step_370 : verifyChunk 370 1=true := by decide +kernel
private theorem step_371 : verifyChunk 371 1=true := by decide +kernel
private theorem step_372 : verifyChunk 372 1=true := by decide +kernel
private theorem step_373 : verifyChunk 373 1=true := by decide +kernel
private theorem step_374 : verifyChunk 374 1=true := by decide +kernel
private theorem step_375 : verifyChunk 375 1=true := by decide +kernel
private theorem step_376 : verifyChunk 376 1=true := by decide +kernel
private theorem step_377 : verifyChunk 377 1=true := by decide +kernel

theorem rows_364 (j : Nat) (lo : 364≤j) (hi : j<378) : rowScore j=(expected j:Int) := by
  by_cases h371 : j<371
  · by_cases h367 : j<367
    · by_cases h365 : j<365
      · exact chunk_at 364 1 step_364 j (by omega) (by omega)
      · by_cases h366 : j<366
        · exact chunk_at 365 1 step_365 j (by omega) (by omega)
        · exact chunk_at 366 1 step_366 j (by omega) (by omega)
    · by_cases h369 : j<369
      · by_cases h368 : j<368
        · exact chunk_at 367 1 step_367 j (by omega) (by omega)
        · exact chunk_at 368 1 step_368 j (by omega) (by omega)
      · by_cases h370 : j<370
        · exact chunk_at 369 1 step_369 j (by omega) (by omega)
        · exact chunk_at 370 1 step_370 j (by omega) (by omega)
  · by_cases h374 : j<374
    · by_cases h372 : j<372
      · exact chunk_at 371 1 step_371 j (by omega) (by omega)
      · by_cases h373 : j<373
        · exact chunk_at 372 1 step_372 j (by omega) (by omega)
        · exact chunk_at 373 1 step_373 j (by omega) (by omega)
    · by_cases h376 : j<376
      · by_cases h375 : j<375
        · exact chunk_at 374 1 step_374 j (by omega) (by omega)
        · exact chunk_at 375 1 step_375 j (by omega) (by omega)
      · by_cases h377 : j<377
        · exact chunk_at 376 1 step_376 j (by omega) (by omega)
        · exact chunk_at 377 1 step_377 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_364
