module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_504 : verifyChunk 504 1=true := by decide +kernel
private theorem step_505 : verifyChunk 505 1=true := by decide +kernel
private theorem step_506 : verifyChunk 506 1=true := by decide +kernel
private theorem step_507 : verifyChunk 507 1=true := by decide +kernel
private theorem step_508 : verifyChunk 508 1=true := by decide +kernel
private theorem step_509 : verifyChunk 509 1=true := by decide +kernel
private theorem step_510 : verifyChunk 510 1=true := by decide +kernel
private theorem step_511 : verifyChunk 511 1=true := by decide +kernel
private theorem step_512 : verifyChunk 512 1=true := by decide +kernel
private theorem step_513 : verifyChunk 513 1=true := by decide +kernel
private theorem step_514 : verifyChunk 514 1=true := by decide +kernel
private theorem step_515 : verifyChunk 515 1=true := by decide +kernel
private theorem step_516 : verifyChunk 516 1=true := by decide +kernel
private theorem step_517 : verifyChunk 517 1=true := by decide +kernel

theorem rows_504 (j : Nat) (lo : 504≤j) (hi : j<518) : rowScore j=(expected j:Int) := by
  by_cases h511 : j<511
  · by_cases h507 : j<507
    · by_cases h505 : j<505
      · exact chunk_at 504 1 step_504 j (by omega) (by omega)
      · by_cases h506 : j<506
        · exact chunk_at 505 1 step_505 j (by omega) (by omega)
        · exact chunk_at 506 1 step_506 j (by omega) (by omega)
    · by_cases h509 : j<509
      · by_cases h508 : j<508
        · exact chunk_at 507 1 step_507 j (by omega) (by omega)
        · exact chunk_at 508 1 step_508 j (by omega) (by omega)
      · by_cases h510 : j<510
        · exact chunk_at 509 1 step_509 j (by omega) (by omega)
        · exact chunk_at 510 1 step_510 j (by omega) (by omega)
  · by_cases h514 : j<514
    · by_cases h512 : j<512
      · exact chunk_at 511 1 step_511 j (by omega) (by omega)
      · by_cases h513 : j<513
        · exact chunk_at 512 1 step_512 j (by omega) (by omega)
        · exact chunk_at 513 1 step_513 j (by omega) (by omega)
    · by_cases h516 : j<516
      · by_cases h515 : j<515
        · exact chunk_at 514 1 step_514 j (by omega) (by omega)
        · exact chunk_at 515 1 step_515 j (by omega) (by omega)
      · by_cases h517 : j<517
        · exact chunk_at 516 1 step_516 j (by omega) (by omega)
        · exact chunk_at 517 1 step_517 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_504
