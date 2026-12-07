module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_588 : verifyChunk 588 1=true := by decide +kernel
private theorem step_589 : verifyChunk 589 1=true := by decide +kernel
private theorem step_590 : verifyChunk 590 1=true := by decide +kernel
private theorem step_591 : verifyChunk 591 1=true := by decide +kernel
private theorem step_592 : verifyChunk 592 1=true := by decide +kernel
private theorem step_593 : verifyChunk 593 1=true := by decide +kernel
private theorem step_594 : verifyChunk 594 1=true := by decide +kernel
private theorem step_595 : verifyChunk 595 1=true := by decide +kernel
private theorem step_596 : verifyChunk 596 1=true := by decide +kernel
private theorem step_597 : verifyChunk 597 1=true := by decide +kernel
private theorem step_598 : verifyChunk 598 1=true := by decide +kernel
private theorem step_599 : verifyChunk 599 1=true := by decide +kernel
private theorem step_600 : verifyChunk 600 1=true := by decide +kernel
private theorem step_601 : verifyChunk 601 1=true := by decide +kernel

theorem rows_588 (j : Nat) (lo : 588≤j) (hi : j<602) : rowScore j=(expected j:Int) := by
  by_cases h595 : j<595
  · by_cases h591 : j<591
    · by_cases h589 : j<589
      · exact chunk_at 588 1 step_588 j (by omega) (by omega)
      · by_cases h590 : j<590
        · exact chunk_at 589 1 step_589 j (by omega) (by omega)
        · exact chunk_at 590 1 step_590 j (by omega) (by omega)
    · by_cases h593 : j<593
      · by_cases h592 : j<592
        · exact chunk_at 591 1 step_591 j (by omega) (by omega)
        · exact chunk_at 592 1 step_592 j (by omega) (by omega)
      · by_cases h594 : j<594
        · exact chunk_at 593 1 step_593 j (by omega) (by omega)
        · exact chunk_at 594 1 step_594 j (by omega) (by omega)
  · by_cases h598 : j<598
    · by_cases h596 : j<596
      · exact chunk_at 595 1 step_595 j (by omega) (by omega)
      · by_cases h597 : j<597
        · exact chunk_at 596 1 step_596 j (by omega) (by omega)
        · exact chunk_at 597 1 step_597 j (by omega) (by omega)
    · by_cases h600 : j<600
      · by_cases h599 : j<599
        · exact chunk_at 598 1 step_598 j (by omega) (by omega)
        · exact chunk_at 599 1 step_599 j (by omega) (by omega)
      · by_cases h601 : j<601
        · exact chunk_at 600 1 step_600 j (by omega) (by omega)
        · exact chunk_at 601 1 step_601 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_588
