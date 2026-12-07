module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_420 : verifyChunk 420 1=true := by decide +kernel
private theorem step_421 : verifyChunk 421 1=true := by decide +kernel
private theorem step_422 : verifyChunk 422 1=true := by decide +kernel
private theorem step_423 : verifyChunk 423 1=true := by decide +kernel
private theorem step_424 : verifyChunk 424 1=true := by decide +kernel
private theorem step_425 : verifyChunk 425 1=true := by decide +kernel
private theorem step_426 : verifyChunk 426 1=true := by decide +kernel
private theorem step_427 : verifyChunk 427 1=true := by decide +kernel
private theorem step_428 : verifyChunk 428 1=true := by decide +kernel
private theorem step_429 : verifyChunk 429 1=true := by decide +kernel
private theorem step_430 : verifyChunk 430 1=true := by decide +kernel
private theorem step_431 : verifyChunk 431 1=true := by decide +kernel
private theorem step_432 : verifyChunk 432 1=true := by decide +kernel
private theorem step_433 : verifyChunk 433 1=true := by decide +kernel

theorem rows_420 (j : Nat) (lo : 420≤j) (hi : j<434) : rowScore j=(expected j:Int) := by
  by_cases h427 : j<427
  · by_cases h423 : j<423
    · by_cases h421 : j<421
      · exact chunk_at 420 1 step_420 j (by omega) (by omega)
      · by_cases h422 : j<422
        · exact chunk_at 421 1 step_421 j (by omega) (by omega)
        · exact chunk_at 422 1 step_422 j (by omega) (by omega)
    · by_cases h425 : j<425
      · by_cases h424 : j<424
        · exact chunk_at 423 1 step_423 j (by omega) (by omega)
        · exact chunk_at 424 1 step_424 j (by omega) (by omega)
      · by_cases h426 : j<426
        · exact chunk_at 425 1 step_425 j (by omega) (by omega)
        · exact chunk_at 426 1 step_426 j (by omega) (by omega)
  · by_cases h430 : j<430
    · by_cases h428 : j<428
      · exact chunk_at 427 1 step_427 j (by omega) (by omega)
      · by_cases h429 : j<429
        · exact chunk_at 428 1 step_428 j (by omega) (by omega)
        · exact chunk_at 429 1 step_429 j (by omega) (by omega)
    · by_cases h432 : j<432
      · by_cases h431 : j<431
        · exact chunk_at 430 1 step_430 j (by omega) (by omega)
        · exact chunk_at 431 1 step_431 j (by omega) (by omega)
      · by_cases h433 : j<433
        · exact chunk_at 432 1 step_432 j (by omega) (by omega)
        · exact chunk_at 433 1 step_433 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_420
