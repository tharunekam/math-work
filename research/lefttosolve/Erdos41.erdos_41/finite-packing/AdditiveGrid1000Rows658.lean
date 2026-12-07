module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_658 : verifyChunk 658 1=true := by decide +kernel
private theorem step_659 : verifyChunk 659 1=true := by decide +kernel
private theorem step_660 : verifyChunk 660 1=true := by decide +kernel
private theorem step_661 : verifyChunk 661 1=true := by decide +kernel
private theorem step_662 : verifyChunk 662 1=true := by decide +kernel
private theorem step_663 : verifyChunk 663 1=true := by decide +kernel
private theorem step_664 : verifyChunk 664 1=true := by decide +kernel
private theorem step_665 : verifyChunk 665 1=true := by decide +kernel
private theorem step_666 : verifyChunk 666 1=true := by decide +kernel
private theorem step_667 : verifyChunk 667 1=true := by decide +kernel
private theorem step_668 : verifyChunk 668 1=true := by decide +kernel
private theorem step_669 : verifyChunk 669 1=true := by decide +kernel
private theorem step_670 : verifyChunk 670 1=true := by decide +kernel
private theorem step_671 : verifyChunk 671 1=true := by decide +kernel

theorem rows_658 (j : Nat) (lo : 658≤j) (hi : j<672) : rowScore j=(expected j:Int) := by
  by_cases h665 : j<665
  · by_cases h661 : j<661
    · by_cases h659 : j<659
      · exact chunk_at 658 1 step_658 j (by omega) (by omega)
      · by_cases h660 : j<660
        · exact chunk_at 659 1 step_659 j (by omega) (by omega)
        · exact chunk_at 660 1 step_660 j (by omega) (by omega)
    · by_cases h663 : j<663
      · by_cases h662 : j<662
        · exact chunk_at 661 1 step_661 j (by omega) (by omega)
        · exact chunk_at 662 1 step_662 j (by omega) (by omega)
      · by_cases h664 : j<664
        · exact chunk_at 663 1 step_663 j (by omega) (by omega)
        · exact chunk_at 664 1 step_664 j (by omega) (by omega)
  · by_cases h668 : j<668
    · by_cases h666 : j<666
      · exact chunk_at 665 1 step_665 j (by omega) (by omega)
      · by_cases h667 : j<667
        · exact chunk_at 666 1 step_666 j (by omega) (by omega)
        · exact chunk_at 667 1 step_667 j (by omega) (by omega)
    · by_cases h670 : j<670
      · by_cases h669 : j<669
        · exact chunk_at 668 1 step_668 j (by omega) (by omega)
        · exact chunk_at 669 1 step_669 j (by omega) (by omega)
      · by_cases h671 : j<671
        · exact chunk_at 670 1 step_670 j (by omega) (by omega)
        · exact chunk_at 671 1 step_671 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_658
