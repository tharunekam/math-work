module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_630 : verifyChunk 630 1=true := by decide +kernel
private theorem step_631 : verifyChunk 631 1=true := by decide +kernel
private theorem step_632 : verifyChunk 632 1=true := by decide +kernel
private theorem step_633 : verifyChunk 633 1=true := by decide +kernel
private theorem step_634 : verifyChunk 634 1=true := by decide +kernel
private theorem step_635 : verifyChunk 635 1=true := by decide +kernel
private theorem step_636 : verifyChunk 636 1=true := by decide +kernel
private theorem step_637 : verifyChunk 637 1=true := by decide +kernel
private theorem step_638 : verifyChunk 638 1=true := by decide +kernel
private theorem step_639 : verifyChunk 639 1=true := by decide +kernel
private theorem step_640 : verifyChunk 640 1=true := by decide +kernel
private theorem step_641 : verifyChunk 641 1=true := by decide +kernel
private theorem step_642 : verifyChunk 642 1=true := by decide +kernel
private theorem step_643 : verifyChunk 643 1=true := by decide +kernel

theorem rows_630 (j : Nat) (lo : 630≤j) (hi : j<644) : rowScore j=(expected j:Int) := by
  by_cases h637 : j<637
  · by_cases h633 : j<633
    · by_cases h631 : j<631
      · exact chunk_at 630 1 step_630 j (by omega) (by omega)
      · by_cases h632 : j<632
        · exact chunk_at 631 1 step_631 j (by omega) (by omega)
        · exact chunk_at 632 1 step_632 j (by omega) (by omega)
    · by_cases h635 : j<635
      · by_cases h634 : j<634
        · exact chunk_at 633 1 step_633 j (by omega) (by omega)
        · exact chunk_at 634 1 step_634 j (by omega) (by omega)
      · by_cases h636 : j<636
        · exact chunk_at 635 1 step_635 j (by omega) (by omega)
        · exact chunk_at 636 1 step_636 j (by omega) (by omega)
  · by_cases h640 : j<640
    · by_cases h638 : j<638
      · exact chunk_at 637 1 step_637 j (by omega) (by omega)
      · by_cases h639 : j<639
        · exact chunk_at 638 1 step_638 j (by omega) (by omega)
        · exact chunk_at 639 1 step_639 j (by omega) (by omega)
    · by_cases h642 : j<642
      · by_cases h641 : j<641
        · exact chunk_at 640 1 step_640 j (by omega) (by omega)
        · exact chunk_at 641 1 step_641 j (by omega) (by omega)
      · by_cases h643 : j<643
        · exact chunk_at 642 1 step_642 j (by omega) (by omega)
        · exact chunk_at 643 1 step_643 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_630
