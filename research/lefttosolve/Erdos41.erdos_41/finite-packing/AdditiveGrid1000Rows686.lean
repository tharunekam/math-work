module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_686 : verifyChunk 686 1=true := by decide +kernel
private theorem step_687 : verifyChunk 687 1=true := by decide +kernel
private theorem step_688 : verifyChunk 688 1=true := by decide +kernel
private theorem step_689 : verifyChunk 689 1=true := by decide +kernel
private theorem step_690 : verifyChunk 690 1=true := by decide +kernel
private theorem step_691 : verifyChunk 691 1=true := by decide +kernel
private theorem step_692 : verifyChunk 692 1=true := by decide +kernel
private theorem step_693 : verifyChunk 693 1=true := by decide +kernel
private theorem step_694 : verifyChunk 694 1=true := by decide +kernel

theorem rows_686 (j : Nat) (lo : 686≤j) (hi : j<695) : rowScore j=(expected j:Int) := by
  by_cases h690 : j<690
  · by_cases h688 : j<688
    · by_cases h687 : j<687
      · exact chunk_at 686 1 step_686 j (by omega) (by omega)
      · exact chunk_at 687 1 step_687 j (by omega) (by omega)
    · by_cases h689 : j<689
      · exact chunk_at 688 1 step_688 j (by omega) (by omega)
      · exact chunk_at 689 1 step_689 j (by omega) (by omega)
  · by_cases h692 : j<692
    · by_cases h691 : j<691
      · exact chunk_at 690 1 step_690 j (by omega) (by omega)
      · exact chunk_at 691 1 step_691 j (by omega) (by omega)
    · by_cases h693 : j<693
      · exact chunk_at 692 1 step_692 j (by omega) (by omega)
      · by_cases h694 : j<694
        · exact chunk_at 693 1 step_693 j (by omega) (by omega)
        · exact chunk_at 694 1 step_694 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_686
