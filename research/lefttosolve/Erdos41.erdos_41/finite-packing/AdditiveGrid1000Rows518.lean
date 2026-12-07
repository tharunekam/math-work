module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_518 : verifyChunk 518 1=true := by decide +kernel
private theorem step_519 : verifyChunk 519 1=true := by decide +kernel
private theorem step_520 : verifyChunk 520 1=true := by decide +kernel
private theorem step_521 : verifyChunk 521 1=true := by decide +kernel
private theorem step_522 : verifyChunk 522 1=true := by decide +kernel
private theorem step_523 : verifyChunk 523 1=true := by decide +kernel
private theorem step_524 : verifyChunk 524 1=true := by decide +kernel
private theorem step_525 : verifyChunk 525 1=true := by decide +kernel
private theorem step_526 : verifyChunk 526 1=true := by decide +kernel
private theorem step_527 : verifyChunk 527 1=true := by decide +kernel
private theorem step_528 : verifyChunk 528 1=true := by decide +kernel
private theorem step_529 : verifyChunk 529 1=true := by decide +kernel
private theorem step_530 : verifyChunk 530 1=true := by decide +kernel
private theorem step_531 : verifyChunk 531 1=true := by decide +kernel

theorem rows_518 (j : Nat) (lo : 518≤j) (hi : j<532) : rowScore j=(expected j:Int) := by
  by_cases h525 : j<525
  · by_cases h521 : j<521
    · by_cases h519 : j<519
      · exact chunk_at 518 1 step_518 j (by omega) (by omega)
      · by_cases h520 : j<520
        · exact chunk_at 519 1 step_519 j (by omega) (by omega)
        · exact chunk_at 520 1 step_520 j (by omega) (by omega)
    · by_cases h523 : j<523
      · by_cases h522 : j<522
        · exact chunk_at 521 1 step_521 j (by omega) (by omega)
        · exact chunk_at 522 1 step_522 j (by omega) (by omega)
      · by_cases h524 : j<524
        · exact chunk_at 523 1 step_523 j (by omega) (by omega)
        · exact chunk_at 524 1 step_524 j (by omega) (by omega)
  · by_cases h528 : j<528
    · by_cases h526 : j<526
      · exact chunk_at 525 1 step_525 j (by omega) (by omega)
      · by_cases h527 : j<527
        · exact chunk_at 526 1 step_526 j (by omega) (by omega)
        · exact chunk_at 527 1 step_527 j (by omega) (by omega)
    · by_cases h530 : j<530
      · by_cases h529 : j<529
        · exact chunk_at 528 1 step_528 j (by omega) (by omega)
        · exact chunk_at 529 1 step_529 j (by omega) (by omega)
      · by_cases h531 : j<531
        · exact chunk_at 530 1 step_530 j (by omega) (by omega)
        · exact chunk_at 531 1 step_531 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_518
