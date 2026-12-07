module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_490 : verifyChunk 490 1=true := by decide +kernel
private theorem step_491 : verifyChunk 491 1=true := by decide +kernel
private theorem step_492 : verifyChunk 492 1=true := by decide +kernel
private theorem step_493 : verifyChunk 493 1=true := by decide +kernel
private theorem step_494 : verifyChunk 494 1=true := by decide +kernel
private theorem step_495 : verifyChunk 495 1=true := by decide +kernel
private theorem step_496 : verifyChunk 496 1=true := by decide +kernel
private theorem step_497 : verifyChunk 497 1=true := by decide +kernel
private theorem step_498 : verifyChunk 498 1=true := by decide +kernel
private theorem step_499 : verifyChunk 499 1=true := by decide +kernel
private theorem step_500 : verifyChunk 500 1=true := by decide +kernel
private theorem step_501 : verifyChunk 501 1=true := by decide +kernel
private theorem step_502 : verifyChunk 502 1=true := by decide +kernel
private theorem step_503 : verifyChunk 503 1=true := by decide +kernel

theorem rows_490 (j : Nat) (lo : 490≤j) (hi : j<504) : rowScore j=(expected j:Int) := by
  by_cases h497 : j<497
  · by_cases h493 : j<493
    · by_cases h491 : j<491
      · exact chunk_at 490 1 step_490 j (by omega) (by omega)
      · by_cases h492 : j<492
        · exact chunk_at 491 1 step_491 j (by omega) (by omega)
        · exact chunk_at 492 1 step_492 j (by omega) (by omega)
    · by_cases h495 : j<495
      · by_cases h494 : j<494
        · exact chunk_at 493 1 step_493 j (by omega) (by omega)
        · exact chunk_at 494 1 step_494 j (by omega) (by omega)
      · by_cases h496 : j<496
        · exact chunk_at 495 1 step_495 j (by omega) (by omega)
        · exact chunk_at 496 1 step_496 j (by omega) (by omega)
  · by_cases h500 : j<500
    · by_cases h498 : j<498
      · exact chunk_at 497 1 step_497 j (by omega) (by omega)
      · by_cases h499 : j<499
        · exact chunk_at 498 1 step_498 j (by omega) (by omega)
        · exact chunk_at 499 1 step_499 j (by omega) (by omega)
    · by_cases h502 : j<502
      · by_cases h501 : j<501
        · exact chunk_at 500 1 step_500 j (by omega) (by omega)
        · exact chunk_at 501 1 step_501 j (by omega) (by omega)
      · by_cases h503 : j<503
        · exact chunk_at 502 1 step_502 j (by omega) (by omega)
        · exact chunk_at 503 1 step_503 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_490
