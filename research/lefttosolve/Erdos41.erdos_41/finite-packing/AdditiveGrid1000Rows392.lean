module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_392 : verifyChunk 392 1=true := by decide +kernel
private theorem step_393 : verifyChunk 393 1=true := by decide +kernel
private theorem step_394 : verifyChunk 394 1=true := by decide +kernel
private theorem step_395 : verifyChunk 395 1=true := by decide +kernel
private theorem step_396 : verifyChunk 396 1=true := by decide +kernel
private theorem step_397 : verifyChunk 397 1=true := by decide +kernel
private theorem step_398 : verifyChunk 398 1=true := by decide +kernel
private theorem step_399 : verifyChunk 399 1=true := by decide +kernel
private theorem step_400 : verifyChunk 400 1=true := by decide +kernel
private theorem step_401 : verifyChunk 401 1=true := by decide +kernel
private theorem step_402 : verifyChunk 402 1=true := by decide +kernel
private theorem step_403 : verifyChunk 403 1=true := by decide +kernel
private theorem step_404 : verifyChunk 404 1=true := by decide +kernel
private theorem step_405 : verifyChunk 405 1=true := by decide +kernel

theorem rows_392 (j : Nat) (lo : 392≤j) (hi : j<406) : rowScore j=(expected j:Int) := by
  by_cases h399 : j<399
  · by_cases h395 : j<395
    · by_cases h393 : j<393
      · exact chunk_at 392 1 step_392 j (by omega) (by omega)
      · by_cases h394 : j<394
        · exact chunk_at 393 1 step_393 j (by omega) (by omega)
        · exact chunk_at 394 1 step_394 j (by omega) (by omega)
    · by_cases h397 : j<397
      · by_cases h396 : j<396
        · exact chunk_at 395 1 step_395 j (by omega) (by omega)
        · exact chunk_at 396 1 step_396 j (by omega) (by omega)
      · by_cases h398 : j<398
        · exact chunk_at 397 1 step_397 j (by omega) (by omega)
        · exact chunk_at 398 1 step_398 j (by omega) (by omega)
  · by_cases h402 : j<402
    · by_cases h400 : j<400
      · exact chunk_at 399 1 step_399 j (by omega) (by omega)
      · by_cases h401 : j<401
        · exact chunk_at 400 1 step_400 j (by omega) (by omega)
        · exact chunk_at 401 1 step_401 j (by omega) (by omega)
    · by_cases h404 : j<404
      · by_cases h403 : j<403
        · exact chunk_at 402 1 step_402 j (by omega) (by omega)
        · exact chunk_at 403 1 step_403 j (by omega) (by omega)
      · by_cases h405 : j<405
        · exact chunk_at 404 1 step_404 j (by omega) (by omega)
        · exact chunk_at 405 1 step_405 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_392
