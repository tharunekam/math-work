module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_602 : verifyChunk 602 1=true := by decide +kernel
private theorem step_603 : verifyChunk 603 1=true := by decide +kernel
private theorem step_604 : verifyChunk 604 1=true := by decide +kernel
private theorem step_605 : verifyChunk 605 1=true := by decide +kernel
private theorem step_606 : verifyChunk 606 1=true := by decide +kernel
private theorem step_607 : verifyChunk 607 1=true := by decide +kernel
private theorem step_608 : verifyChunk 608 1=true := by decide +kernel
private theorem step_609 : verifyChunk 609 1=true := by decide +kernel
private theorem step_610 : verifyChunk 610 1=true := by decide +kernel
private theorem step_611 : verifyChunk 611 1=true := by decide +kernel
private theorem step_612 : verifyChunk 612 1=true := by decide +kernel
private theorem step_613 : verifyChunk 613 1=true := by decide +kernel
private theorem step_614 : verifyChunk 614 1=true := by decide +kernel
private theorem step_615 : verifyChunk 615 1=true := by decide +kernel

theorem rows_602 (j : Nat) (lo : 602≤j) (hi : j<616) : rowScore j=(expected j:Int) := by
  by_cases h609 : j<609
  · by_cases h605 : j<605
    · by_cases h603 : j<603
      · exact chunk_at 602 1 step_602 j (by omega) (by omega)
      · by_cases h604 : j<604
        · exact chunk_at 603 1 step_603 j (by omega) (by omega)
        · exact chunk_at 604 1 step_604 j (by omega) (by omega)
    · by_cases h607 : j<607
      · by_cases h606 : j<606
        · exact chunk_at 605 1 step_605 j (by omega) (by omega)
        · exact chunk_at 606 1 step_606 j (by omega) (by omega)
      · by_cases h608 : j<608
        · exact chunk_at 607 1 step_607 j (by omega) (by omega)
        · exact chunk_at 608 1 step_608 j (by omega) (by omega)
  · by_cases h612 : j<612
    · by_cases h610 : j<610
      · exact chunk_at 609 1 step_609 j (by omega) (by omega)
      · by_cases h611 : j<611
        · exact chunk_at 610 1 step_610 j (by omega) (by omega)
        · exact chunk_at 611 1 step_611 j (by omega) (by omega)
    · by_cases h614 : j<614
      · by_cases h613 : j<613
        · exact chunk_at 612 1 step_612 j (by omega) (by omega)
        · exact chunk_at 613 1 step_613 j (by omega) (by omega)
      · by_cases h615 : j<615
        · exact chunk_at 614 1 step_614 j (by omega) (by omega)
        · exact chunk_at 615 1 step_615 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_602
