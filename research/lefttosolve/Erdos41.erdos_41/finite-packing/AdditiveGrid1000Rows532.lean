module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_532 : verifyChunk 532 1=true := by decide +kernel
private theorem step_533 : verifyChunk 533 1=true := by decide +kernel
private theorem step_534 : verifyChunk 534 1=true := by decide +kernel
private theorem step_535 : verifyChunk 535 1=true := by decide +kernel
private theorem step_536 : verifyChunk 536 1=true := by decide +kernel
private theorem step_537 : verifyChunk 537 1=true := by decide +kernel
private theorem step_538 : verifyChunk 538 1=true := by decide +kernel
private theorem step_539 : verifyChunk 539 1=true := by decide +kernel
private theorem step_540 : verifyChunk 540 1=true := by decide +kernel
private theorem step_541 : verifyChunk 541 1=true := by decide +kernel
private theorem step_542 : verifyChunk 542 1=true := by decide +kernel
private theorem step_543 : verifyChunk 543 1=true := by decide +kernel
private theorem step_544 : verifyChunk 544 1=true := by decide +kernel
private theorem step_545 : verifyChunk 545 1=true := by decide +kernel

theorem rows_532 (j : Nat) (lo : 532≤j) (hi : j<546) : rowScore j=(expected j:Int) := by
  by_cases h539 : j<539
  · by_cases h535 : j<535
    · by_cases h533 : j<533
      · exact chunk_at 532 1 step_532 j (by omega) (by omega)
      · by_cases h534 : j<534
        · exact chunk_at 533 1 step_533 j (by omega) (by omega)
        · exact chunk_at 534 1 step_534 j (by omega) (by omega)
    · by_cases h537 : j<537
      · by_cases h536 : j<536
        · exact chunk_at 535 1 step_535 j (by omega) (by omega)
        · exact chunk_at 536 1 step_536 j (by omega) (by omega)
      · by_cases h538 : j<538
        · exact chunk_at 537 1 step_537 j (by omega) (by omega)
        · exact chunk_at 538 1 step_538 j (by omega) (by omega)
  · by_cases h542 : j<542
    · by_cases h540 : j<540
      · exact chunk_at 539 1 step_539 j (by omega) (by omega)
      · by_cases h541 : j<541
        · exact chunk_at 540 1 step_540 j (by omega) (by omega)
        · exact chunk_at 541 1 step_541 j (by omega) (by omega)
    · by_cases h544 : j<544
      · by_cases h543 : j<543
        · exact chunk_at 542 1 step_542 j (by omega) (by omega)
        · exact chunk_at 543 1 step_543 j (by omega) (by omega)
      · by_cases h545 : j<545
        · exact chunk_at 544 1 step_544 j (by omega) (by omega)
        · exact chunk_at 545 1 step_545 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_532
