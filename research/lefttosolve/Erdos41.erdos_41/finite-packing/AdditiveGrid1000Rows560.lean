module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_560 : verifyChunk 560 1=true := by decide +kernel
private theorem step_561 : verifyChunk 561 1=true := by decide +kernel
private theorem step_562 : verifyChunk 562 1=true := by decide +kernel
private theorem step_563 : verifyChunk 563 1=true := by decide +kernel
private theorem step_564 : verifyChunk 564 1=true := by decide +kernel
private theorem step_565 : verifyChunk 565 1=true := by decide +kernel
private theorem step_566 : verifyChunk 566 1=true := by decide +kernel
private theorem step_567 : verifyChunk 567 1=true := by decide +kernel
private theorem step_568 : verifyChunk 568 1=true := by decide +kernel
private theorem step_569 : verifyChunk 569 1=true := by decide +kernel
private theorem step_570 : verifyChunk 570 1=true := by decide +kernel
private theorem step_571 : verifyChunk 571 1=true := by decide +kernel
private theorem step_572 : verifyChunk 572 1=true := by decide +kernel
private theorem step_573 : verifyChunk 573 1=true := by decide +kernel

theorem rows_560 (j : Nat) (lo : 560≤j) (hi : j<574) : rowScore j=(expected j:Int) := by
  by_cases h567 : j<567
  · by_cases h563 : j<563
    · by_cases h561 : j<561
      · exact chunk_at 560 1 step_560 j (by omega) (by omega)
      · by_cases h562 : j<562
        · exact chunk_at 561 1 step_561 j (by omega) (by omega)
        · exact chunk_at 562 1 step_562 j (by omega) (by omega)
    · by_cases h565 : j<565
      · by_cases h564 : j<564
        · exact chunk_at 563 1 step_563 j (by omega) (by omega)
        · exact chunk_at 564 1 step_564 j (by omega) (by omega)
      · by_cases h566 : j<566
        · exact chunk_at 565 1 step_565 j (by omega) (by omega)
        · exact chunk_at 566 1 step_566 j (by omega) (by omega)
  · by_cases h570 : j<570
    · by_cases h568 : j<568
      · exact chunk_at 567 1 step_567 j (by omega) (by omega)
      · by_cases h569 : j<569
        · exact chunk_at 568 1 step_568 j (by omega) (by omega)
        · exact chunk_at 569 1 step_569 j (by omega) (by omega)
    · by_cases h572 : j<572
      · by_cases h571 : j<571
        · exact chunk_at 570 1 step_570 j (by omega) (by omega)
        · exact chunk_at 571 1 step_571 j (by omega) (by omega)
      · by_cases h573 : j<573
        · exact chunk_at 572 1 step_572 j (by omega) (by omega)
        · exact chunk_at 573 1 step_573 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_560
