module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_448 : verifyChunk 448 1=true := by decide +kernel
private theorem step_449 : verifyChunk 449 1=true := by decide +kernel
private theorem step_450 : verifyChunk 450 1=true := by decide +kernel
private theorem step_451 : verifyChunk 451 1=true := by decide +kernel
private theorem step_452 : verifyChunk 452 1=true := by decide +kernel
private theorem step_453 : verifyChunk 453 1=true := by decide +kernel
private theorem step_454 : verifyChunk 454 1=true := by decide +kernel
private theorem step_455 : verifyChunk 455 1=true := by decide +kernel
private theorem step_456 : verifyChunk 456 1=true := by decide +kernel
private theorem step_457 : verifyChunk 457 1=true := by decide +kernel
private theorem step_458 : verifyChunk 458 1=true := by decide +kernel
private theorem step_459 : verifyChunk 459 1=true := by decide +kernel
private theorem step_460 : verifyChunk 460 1=true := by decide +kernel
private theorem step_461 : verifyChunk 461 1=true := by decide +kernel

theorem rows_448 (j : Nat) (lo : 448≤j) (hi : j<462) : rowScore j=(expected j:Int) := by
  by_cases h455 : j<455
  · by_cases h451 : j<451
    · by_cases h449 : j<449
      · exact chunk_at 448 1 step_448 j (by omega) (by omega)
      · by_cases h450 : j<450
        · exact chunk_at 449 1 step_449 j (by omega) (by omega)
        · exact chunk_at 450 1 step_450 j (by omega) (by omega)
    · by_cases h453 : j<453
      · by_cases h452 : j<452
        · exact chunk_at 451 1 step_451 j (by omega) (by omega)
        · exact chunk_at 452 1 step_452 j (by omega) (by omega)
      · by_cases h454 : j<454
        · exact chunk_at 453 1 step_453 j (by omega) (by omega)
        · exact chunk_at 454 1 step_454 j (by omega) (by omega)
  · by_cases h458 : j<458
    · by_cases h456 : j<456
      · exact chunk_at 455 1 step_455 j (by omega) (by omega)
      · by_cases h457 : j<457
        · exact chunk_at 456 1 step_456 j (by omega) (by omega)
        · exact chunk_at 457 1 step_457 j (by omega) (by omega)
    · by_cases h460 : j<460
      · by_cases h459 : j<459
        · exact chunk_at 458 1 step_458 j (by omega) (by omega)
        · exact chunk_at 459 1 step_459 j (by omega) (by omega)
      · by_cases h461 : j<461
        · exact chunk_at 460 1 step_460 j (by omega) (by omega)
        · exact chunk_at 461 1 step_461 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_448
