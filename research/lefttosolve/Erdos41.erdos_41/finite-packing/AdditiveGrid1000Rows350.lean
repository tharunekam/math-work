module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_350 : verifyChunk 350 1=true := by decide +kernel
private theorem step_351 : verifyChunk 351 1=true := by decide +kernel
private theorem step_352 : verifyChunk 352 1=true := by decide +kernel
private theorem step_353 : verifyChunk 353 1=true := by decide +kernel
private theorem step_354 : verifyChunk 354 1=true := by decide +kernel
private theorem step_355 : verifyChunk 355 1=true := by decide +kernel
private theorem step_356 : verifyChunk 356 1=true := by decide +kernel
private theorem step_357 : verifyChunk 357 1=true := by decide +kernel
private theorem step_358 : verifyChunk 358 1=true := by decide +kernel
private theorem step_359 : verifyChunk 359 1=true := by decide +kernel
private theorem step_360 : verifyChunk 360 1=true := by decide +kernel
private theorem step_361 : verifyChunk 361 1=true := by decide +kernel
private theorem step_362 : verifyChunk 362 1=true := by decide +kernel
private theorem step_363 : verifyChunk 363 1=true := by decide +kernel

theorem rows_350 (j : Nat) (lo : 350≤j) (hi : j<364) : rowScore j=(expected j:Int) := by
  by_cases h357 : j<357
  · by_cases h353 : j<353
    · by_cases h351 : j<351
      · exact chunk_at 350 1 step_350 j (by omega) (by omega)
      · by_cases h352 : j<352
        · exact chunk_at 351 1 step_351 j (by omega) (by omega)
        · exact chunk_at 352 1 step_352 j (by omega) (by omega)
    · by_cases h355 : j<355
      · by_cases h354 : j<354
        · exact chunk_at 353 1 step_353 j (by omega) (by omega)
        · exact chunk_at 354 1 step_354 j (by omega) (by omega)
      · by_cases h356 : j<356
        · exact chunk_at 355 1 step_355 j (by omega) (by omega)
        · exact chunk_at 356 1 step_356 j (by omega) (by omega)
  · by_cases h360 : j<360
    · by_cases h358 : j<358
      · exact chunk_at 357 1 step_357 j (by omega) (by omega)
      · by_cases h359 : j<359
        · exact chunk_at 358 1 step_358 j (by omega) (by omega)
        · exact chunk_at 359 1 step_359 j (by omega) (by omega)
    · by_cases h362 : j<362
      · by_cases h361 : j<361
        · exact chunk_at 360 1 step_360 j (by omega) (by omega)
        · exact chunk_at 361 1 step_361 j (by omega) (by omega)
      · by_cases h363 : j<363
        · exact chunk_at 362 1 step_362 j (by omega) (by omega)
        · exact chunk_at 363 1 step_363 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_350
