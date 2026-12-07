module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_462 : verifyChunk 462 1=true := by decide +kernel
private theorem step_463 : verifyChunk 463 1=true := by decide +kernel
private theorem step_464 : verifyChunk 464 1=true := by decide +kernel
private theorem step_465 : verifyChunk 465 1=true := by decide +kernel
private theorem step_466 : verifyChunk 466 1=true := by decide +kernel
private theorem step_467 : verifyChunk 467 1=true := by decide +kernel
private theorem step_468 : verifyChunk 468 1=true := by decide +kernel
private theorem step_469 : verifyChunk 469 1=true := by decide +kernel
private theorem step_470 : verifyChunk 470 1=true := by decide +kernel
private theorem step_471 : verifyChunk 471 1=true := by decide +kernel
private theorem step_472 : verifyChunk 472 1=true := by decide +kernel
private theorem step_473 : verifyChunk 473 1=true := by decide +kernel
private theorem step_474 : verifyChunk 474 1=true := by decide +kernel
private theorem step_475 : verifyChunk 475 1=true := by decide +kernel

theorem rows_462 (j : Nat) (lo : 462≤j) (hi : j<476) : rowScore j=(expected j:Int) := by
  by_cases h469 : j<469
  · by_cases h465 : j<465
    · by_cases h463 : j<463
      · exact chunk_at 462 1 step_462 j (by omega) (by omega)
      · by_cases h464 : j<464
        · exact chunk_at 463 1 step_463 j (by omega) (by omega)
        · exact chunk_at 464 1 step_464 j (by omega) (by omega)
    · by_cases h467 : j<467
      · by_cases h466 : j<466
        · exact chunk_at 465 1 step_465 j (by omega) (by omega)
        · exact chunk_at 466 1 step_466 j (by omega) (by omega)
      · by_cases h468 : j<468
        · exact chunk_at 467 1 step_467 j (by omega) (by omega)
        · exact chunk_at 468 1 step_468 j (by omega) (by omega)
  · by_cases h472 : j<472
    · by_cases h470 : j<470
      · exact chunk_at 469 1 step_469 j (by omega) (by omega)
      · by_cases h471 : j<471
        · exact chunk_at 470 1 step_470 j (by omega) (by omega)
        · exact chunk_at 471 1 step_471 j (by omega) (by omega)
    · by_cases h474 : j<474
      · by_cases h473 : j<473
        · exact chunk_at 472 1 step_472 j (by omega) (by omega)
        · exact chunk_at 473 1 step_473 j (by omega) (by omega)
      · by_cases h475 : j<475
        · exact chunk_at 474 1 step_474 j (by omega) (by omega)
        · exact chunk_at 475 1 step_475 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_462
