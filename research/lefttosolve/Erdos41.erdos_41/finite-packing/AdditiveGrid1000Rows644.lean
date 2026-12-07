module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_644 : verifyChunk 644 1=true := by decide +kernel
private theorem step_645 : verifyChunk 645 1=true := by decide +kernel
private theorem step_646 : verifyChunk 646 1=true := by decide +kernel
private theorem step_647 : verifyChunk 647 1=true := by decide +kernel
private theorem step_648 : verifyChunk 648 1=true := by decide +kernel
private theorem step_649 : verifyChunk 649 1=true := by decide +kernel
private theorem step_650 : verifyChunk 650 1=true := by decide +kernel
private theorem step_651 : verifyChunk 651 1=true := by decide +kernel
private theorem step_652 : verifyChunk 652 1=true := by decide +kernel
private theorem step_653 : verifyChunk 653 1=true := by decide +kernel
private theorem step_654 : verifyChunk 654 1=true := by decide +kernel
private theorem step_655 : verifyChunk 655 1=true := by decide +kernel
private theorem step_656 : verifyChunk 656 1=true := by decide +kernel
private theorem step_657 : verifyChunk 657 1=true := by decide +kernel

theorem rows_644 (j : Nat) (lo : 644≤j) (hi : j<658) : rowScore j=(expected j:Int) := by
  by_cases h651 : j<651
  · by_cases h647 : j<647
    · by_cases h645 : j<645
      · exact chunk_at 644 1 step_644 j (by omega) (by omega)
      · by_cases h646 : j<646
        · exact chunk_at 645 1 step_645 j (by omega) (by omega)
        · exact chunk_at 646 1 step_646 j (by omega) (by omega)
    · by_cases h649 : j<649
      · by_cases h648 : j<648
        · exact chunk_at 647 1 step_647 j (by omega) (by omega)
        · exact chunk_at 648 1 step_648 j (by omega) (by omega)
      · by_cases h650 : j<650
        · exact chunk_at 649 1 step_649 j (by omega) (by omega)
        · exact chunk_at 650 1 step_650 j (by omega) (by omega)
  · by_cases h654 : j<654
    · by_cases h652 : j<652
      · exact chunk_at 651 1 step_651 j (by omega) (by omega)
      · by_cases h653 : j<653
        · exact chunk_at 652 1 step_652 j (by omega) (by omega)
        · exact chunk_at 653 1 step_653 j (by omega) (by omega)
    · by_cases h656 : j<656
      · by_cases h655 : j<655
        · exact chunk_at 654 1 step_654 j (by omega) (by omega)
        · exact chunk_at 655 1 step_655 j (by omega) (by omega)
      · by_cases h657 : j<657
        · exact chunk_at 656 1 step_656 j (by omega) (by omega)
        · exact chunk_at 657 1 step_657 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_644
