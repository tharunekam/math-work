module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_434 : verifyChunk 434 1=true := by decide +kernel
private theorem step_435 : verifyChunk 435 1=true := by decide +kernel
private theorem step_436 : verifyChunk 436 1=true := by decide +kernel
private theorem step_437 : verifyChunk 437 1=true := by decide +kernel
private theorem step_438 : verifyChunk 438 1=true := by decide +kernel
private theorem step_439 : verifyChunk 439 1=true := by decide +kernel
private theorem step_440 : verifyChunk 440 1=true := by decide +kernel
private theorem step_441 : verifyChunk 441 1=true := by decide +kernel
private theorem step_442 : verifyChunk 442 1=true := by decide +kernel
private theorem step_443 : verifyChunk 443 1=true := by decide +kernel
private theorem step_444 : verifyChunk 444 1=true := by decide +kernel
private theorem step_445 : verifyChunk 445 1=true := by decide +kernel
private theorem step_446 : verifyChunk 446 1=true := by decide +kernel
private theorem step_447 : verifyChunk 447 1=true := by decide +kernel

theorem rows_434 (j : Nat) (lo : 434≤j) (hi : j<448) : rowScore j=(expected j:Int) := by
  by_cases h441 : j<441
  · by_cases h437 : j<437
    · by_cases h435 : j<435
      · exact chunk_at 434 1 step_434 j (by omega) (by omega)
      · by_cases h436 : j<436
        · exact chunk_at 435 1 step_435 j (by omega) (by omega)
        · exact chunk_at 436 1 step_436 j (by omega) (by omega)
    · by_cases h439 : j<439
      · by_cases h438 : j<438
        · exact chunk_at 437 1 step_437 j (by omega) (by omega)
        · exact chunk_at 438 1 step_438 j (by omega) (by omega)
      · by_cases h440 : j<440
        · exact chunk_at 439 1 step_439 j (by omega) (by omega)
        · exact chunk_at 440 1 step_440 j (by omega) (by omega)
  · by_cases h444 : j<444
    · by_cases h442 : j<442
      · exact chunk_at 441 1 step_441 j (by omega) (by omega)
      · by_cases h443 : j<443
        · exact chunk_at 442 1 step_442 j (by omega) (by omega)
        · exact chunk_at 443 1 step_443 j (by omega) (by omega)
    · by_cases h446 : j<446
      · by_cases h445 : j<445
        · exact chunk_at 444 1 step_444 j (by omega) (by omega)
        · exact chunk_at 445 1 step_445 j (by omega) (by omega)
      · by_cases h447 : j<447
        · exact chunk_at 446 1 step_446 j (by omega) (by omega)
        · exact chunk_at 447 1 step_447 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_434
