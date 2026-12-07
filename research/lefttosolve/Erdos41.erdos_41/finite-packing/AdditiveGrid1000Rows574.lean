module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_574 : verifyChunk 574 1=true := by decide +kernel
private theorem step_575 : verifyChunk 575 1=true := by decide +kernel
private theorem step_576 : verifyChunk 576 1=true := by decide +kernel
private theorem step_577 : verifyChunk 577 1=true := by decide +kernel
private theorem step_578 : verifyChunk 578 1=true := by decide +kernel
private theorem step_579 : verifyChunk 579 1=true := by decide +kernel
private theorem step_580 : verifyChunk 580 1=true := by decide +kernel
private theorem step_581 : verifyChunk 581 1=true := by decide +kernel
private theorem step_582 : verifyChunk 582 1=true := by decide +kernel
private theorem step_583 : verifyChunk 583 1=true := by decide +kernel
private theorem step_584 : verifyChunk 584 1=true := by decide +kernel
private theorem step_585 : verifyChunk 585 1=true := by decide +kernel
private theorem step_586 : verifyChunk 586 1=true := by decide +kernel
private theorem step_587 : verifyChunk 587 1=true := by decide +kernel

theorem rows_574 (j : Nat) (lo : 574≤j) (hi : j<588) : rowScore j=(expected j:Int) := by
  by_cases h581 : j<581
  · by_cases h577 : j<577
    · by_cases h575 : j<575
      · exact chunk_at 574 1 step_574 j (by omega) (by omega)
      · by_cases h576 : j<576
        · exact chunk_at 575 1 step_575 j (by omega) (by omega)
        · exact chunk_at 576 1 step_576 j (by omega) (by omega)
    · by_cases h579 : j<579
      · by_cases h578 : j<578
        · exact chunk_at 577 1 step_577 j (by omega) (by omega)
        · exact chunk_at 578 1 step_578 j (by omega) (by omega)
      · by_cases h580 : j<580
        · exact chunk_at 579 1 step_579 j (by omega) (by omega)
        · exact chunk_at 580 1 step_580 j (by omega) (by omega)
  · by_cases h584 : j<584
    · by_cases h582 : j<582
      · exact chunk_at 581 1 step_581 j (by omega) (by omega)
      · by_cases h583 : j<583
        · exact chunk_at 582 1 step_582 j (by omega) (by omega)
        · exact chunk_at 583 1 step_583 j (by omega) (by omega)
    · by_cases h586 : j<586
      · by_cases h585 : j<585
        · exact chunk_at 584 1 step_584 j (by omega) (by omega)
        · exact chunk_at 585 1 step_585 j (by omega) (by omega)
      · by_cases h587 : j<587
        · exact chunk_at 586 1 step_586 j (by omega) (by omega)
        · exact chunk_at 587 1 step_587 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_574
