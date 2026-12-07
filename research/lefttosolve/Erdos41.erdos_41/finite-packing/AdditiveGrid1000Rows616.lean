module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_616 : verifyChunk 616 1=true := by decide +kernel
private theorem step_617 : verifyChunk 617 1=true := by decide +kernel
private theorem step_618 : verifyChunk 618 1=true := by decide +kernel
private theorem step_619 : verifyChunk 619 1=true := by decide +kernel
private theorem step_620 : verifyChunk 620 1=true := by decide +kernel
private theorem step_621 : verifyChunk 621 1=true := by decide +kernel
private theorem step_622 : verifyChunk 622 1=true := by decide +kernel
private theorem step_623 : verifyChunk 623 1=true := by decide +kernel
private theorem step_624 : verifyChunk 624 1=true := by decide +kernel
private theorem step_625 : verifyChunk 625 1=true := by decide +kernel
private theorem step_626 : verifyChunk 626 1=true := by decide +kernel
private theorem step_627 : verifyChunk 627 1=true := by decide +kernel
private theorem step_628 : verifyChunk 628 1=true := by decide +kernel
private theorem step_629 : verifyChunk 629 1=true := by decide +kernel

theorem rows_616 (j : Nat) (lo : 616≤j) (hi : j<630) : rowScore j=(expected j:Int) := by
  by_cases h623 : j<623
  · by_cases h619 : j<619
    · by_cases h617 : j<617
      · exact chunk_at 616 1 step_616 j (by omega) (by omega)
      · by_cases h618 : j<618
        · exact chunk_at 617 1 step_617 j (by omega) (by omega)
        · exact chunk_at 618 1 step_618 j (by omega) (by omega)
    · by_cases h621 : j<621
      · by_cases h620 : j<620
        · exact chunk_at 619 1 step_619 j (by omega) (by omega)
        · exact chunk_at 620 1 step_620 j (by omega) (by omega)
      · by_cases h622 : j<622
        · exact chunk_at 621 1 step_621 j (by omega) (by omega)
        · exact chunk_at 622 1 step_622 j (by omega) (by omega)
  · by_cases h626 : j<626
    · by_cases h624 : j<624
      · exact chunk_at 623 1 step_623 j (by omega) (by omega)
      · by_cases h625 : j<625
        · exact chunk_at 624 1 step_624 j (by omega) (by omega)
        · exact chunk_at 625 1 step_625 j (by omega) (by omega)
    · by_cases h628 : j<628
      · by_cases h627 : j<627
        · exact chunk_at 626 1 step_626 j (by omega) (by omega)
        · exact chunk_at 627 1 step_627 j (by omega) (by omega)
      · by_cases h629 : j<629
        · exact chunk_at 628 1 step_628 j (by omega) (by omega)
        · exact chunk_at 629 1 step_629 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_616
