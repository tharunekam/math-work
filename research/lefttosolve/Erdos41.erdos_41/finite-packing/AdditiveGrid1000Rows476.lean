module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_476 : verifyChunk 476 1=true := by decide +kernel
private theorem step_477 : verifyChunk 477 1=true := by decide +kernel
private theorem step_478 : verifyChunk 478 1=true := by decide +kernel
private theorem step_479 : verifyChunk 479 1=true := by decide +kernel
private theorem step_480 : verifyChunk 480 1=true := by decide +kernel
private theorem step_481 : verifyChunk 481 1=true := by decide +kernel
private theorem step_482 : verifyChunk 482 1=true := by decide +kernel
private theorem step_483 : verifyChunk 483 1=true := by decide +kernel
private theorem step_484 : verifyChunk 484 1=true := by decide +kernel
private theorem step_485 : verifyChunk 485 1=true := by decide +kernel
private theorem step_486 : verifyChunk 486 1=true := by decide +kernel
private theorem step_487 : verifyChunk 487 1=true := by decide +kernel
private theorem step_488 : verifyChunk 488 1=true := by decide +kernel
private theorem step_489 : verifyChunk 489 1=true := by decide +kernel

theorem rows_476 (j : Nat) (lo : 476≤j) (hi : j<490) : rowScore j=(expected j:Int) := by
  by_cases h483 : j<483
  · by_cases h479 : j<479
    · by_cases h477 : j<477
      · exact chunk_at 476 1 step_476 j (by omega) (by omega)
      · by_cases h478 : j<478
        · exact chunk_at 477 1 step_477 j (by omega) (by omega)
        · exact chunk_at 478 1 step_478 j (by omega) (by omega)
    · by_cases h481 : j<481
      · by_cases h480 : j<480
        · exact chunk_at 479 1 step_479 j (by omega) (by omega)
        · exact chunk_at 480 1 step_480 j (by omega) (by omega)
      · by_cases h482 : j<482
        · exact chunk_at 481 1 step_481 j (by omega) (by omega)
        · exact chunk_at 482 1 step_482 j (by omega) (by omega)
  · by_cases h486 : j<486
    · by_cases h484 : j<484
      · exact chunk_at 483 1 step_483 j (by omega) (by omega)
      · by_cases h485 : j<485
        · exact chunk_at 484 1 step_484 j (by omega) (by omega)
        · exact chunk_at 485 1 step_485 j (by omega) (by omega)
    · by_cases h488 : j<488
      · by_cases h487 : j<487
        · exact chunk_at 486 1 step_486 j (by omega) (by omega)
        · exact chunk_at 487 1 step_487 j (by omega) (by omega)
      · by_cases h489 : j<489
        · exact chunk_at 488 1 step_488 j (by omega) (by omega)
        · exact chunk_at 489 1 step_489 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_476
