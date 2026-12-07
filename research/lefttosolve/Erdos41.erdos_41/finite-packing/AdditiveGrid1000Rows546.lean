module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_546 : verifyChunk 546 1=true := by decide +kernel
private theorem step_547 : verifyChunk 547 1=true := by decide +kernel
private theorem step_548 : verifyChunk 548 1=true := by decide +kernel
private theorem step_549 : verifyChunk 549 1=true := by decide +kernel
private theorem step_550 : verifyChunk 550 1=true := by decide +kernel
private theorem step_551 : verifyChunk 551 1=true := by decide +kernel
private theorem step_552 : verifyChunk 552 1=true := by decide +kernel
private theorem step_553 : verifyChunk 553 1=true := by decide +kernel
private theorem step_554 : verifyChunk 554 1=true := by decide +kernel
private theorem step_555 : verifyChunk 555 1=true := by decide +kernel
private theorem step_556 : verifyChunk 556 1=true := by decide +kernel
private theorem step_557 : verifyChunk 557 1=true := by decide +kernel
private theorem step_558 : verifyChunk 558 1=true := by decide +kernel
private theorem step_559 : verifyChunk 559 1=true := by decide +kernel

theorem rows_546 (j : Nat) (lo : 546≤j) (hi : j<560) : rowScore j=(expected j:Int) := by
  by_cases h553 : j<553
  · by_cases h549 : j<549
    · by_cases h547 : j<547
      · exact chunk_at 546 1 step_546 j (by omega) (by omega)
      · by_cases h548 : j<548
        · exact chunk_at 547 1 step_547 j (by omega) (by omega)
        · exact chunk_at 548 1 step_548 j (by omega) (by omega)
    · by_cases h551 : j<551
      · by_cases h550 : j<550
        · exact chunk_at 549 1 step_549 j (by omega) (by omega)
        · exact chunk_at 550 1 step_550 j (by omega) (by omega)
      · by_cases h552 : j<552
        · exact chunk_at 551 1 step_551 j (by omega) (by omega)
        · exact chunk_at 552 1 step_552 j (by omega) (by omega)
  · by_cases h556 : j<556
    · by_cases h554 : j<554
      · exact chunk_at 553 1 step_553 j (by omega) (by omega)
      · by_cases h555 : j<555
        · exact chunk_at 554 1 step_554 j (by omega) (by omega)
        · exact chunk_at 555 1 step_555 j (by omega) (by omega)
    · by_cases h558 : j<558
      · by_cases h557 : j<557
        · exact chunk_at 556 1 step_556 j (by omega) (by omega)
        · exact chunk_at 557 1 step_557 j (by omega) (by omega)
      · by_cases h559 : j<559
        · exact chunk_at 558 1 step_558 j (by omega) (by omega)
        · exact chunk_at 559 1 step_559 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_546
