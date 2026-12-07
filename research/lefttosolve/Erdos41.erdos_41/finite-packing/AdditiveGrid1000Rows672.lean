module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_672 : verifyChunk 672 1=true := by decide +kernel
private theorem step_673 : verifyChunk 673 1=true := by decide +kernel
private theorem step_674 : verifyChunk 674 1=true := by decide +kernel
private theorem step_675 : verifyChunk 675 1=true := by decide +kernel
private theorem step_676 : verifyChunk 676 1=true := by decide +kernel
private theorem step_677 : verifyChunk 677 1=true := by decide +kernel
private theorem step_678 : verifyChunk 678 1=true := by decide +kernel
private theorem step_679 : verifyChunk 679 1=true := by decide +kernel
private theorem step_680 : verifyChunk 680 1=true := by decide +kernel
private theorem step_681 : verifyChunk 681 1=true := by decide +kernel
private theorem step_682 : verifyChunk 682 1=true := by decide +kernel
private theorem step_683 : verifyChunk 683 1=true := by decide +kernel
private theorem step_684 : verifyChunk 684 1=true := by decide +kernel
private theorem step_685 : verifyChunk 685 1=true := by decide +kernel

theorem rows_672 (j : Nat) (lo : 672≤j) (hi : j<686) : rowScore j=(expected j:Int) := by
  by_cases h679 : j<679
  · by_cases h675 : j<675
    · by_cases h673 : j<673
      · exact chunk_at 672 1 step_672 j (by omega) (by omega)
      · by_cases h674 : j<674
        · exact chunk_at 673 1 step_673 j (by omega) (by omega)
        · exact chunk_at 674 1 step_674 j (by omega) (by omega)
    · by_cases h677 : j<677
      · by_cases h676 : j<676
        · exact chunk_at 675 1 step_675 j (by omega) (by omega)
        · exact chunk_at 676 1 step_676 j (by omega) (by omega)
      · by_cases h678 : j<678
        · exact chunk_at 677 1 step_677 j (by omega) (by omega)
        · exact chunk_at 678 1 step_678 j (by omega) (by omega)
  · by_cases h682 : j<682
    · by_cases h680 : j<680
      · exact chunk_at 679 1 step_679 j (by omega) (by omega)
      · by_cases h681 : j<681
        · exact chunk_at 680 1 step_680 j (by omega) (by omega)
        · exact chunk_at 681 1 step_681 j (by omega) (by omega)
    · by_cases h684 : j<684
      · by_cases h683 : j<683
        · exact chunk_at 682 1 step_682 j (by omega) (by omega)
        · exact chunk_at 683 1 step_683 j (by omega) (by omega)
      · by_cases h685 : j<685
        · exact chunk_at 684 1 step_684 j (by omega) (by omega)
        · exact chunk_at 685 1 step_685 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_672
