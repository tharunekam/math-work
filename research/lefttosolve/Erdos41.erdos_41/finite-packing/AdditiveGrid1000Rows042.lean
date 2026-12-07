module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_42 : verifyChunk 42 1=true := by decide +kernel
private theorem step_43 : verifyChunk 43 1=true := by decide +kernel
private theorem step_44 : verifyChunk 44 1=true := by decide +kernel
private theorem step_45 : verifyChunk 45 1=true := by decide +kernel
private theorem step_46 : verifyChunk 46 1=true := by decide +kernel
private theorem step_47 : verifyChunk 47 1=true := by decide +kernel
private theorem step_48 : verifyChunk 48 1=true := by decide +kernel
private theorem step_49 : verifyChunk 49 1=true := by decide +kernel
private theorem step_50 : verifyChunk 50 1=true := by decide +kernel
private theorem step_51 : verifyChunk 51 1=true := by decide +kernel
private theorem step_52 : verifyChunk 52 1=true := by decide +kernel
private theorem step_53 : verifyChunk 53 1=true := by decide +kernel
private theorem step_54 : verifyChunk 54 1=true := by decide +kernel
private theorem step_55 : verifyChunk 55 1=true := by decide +kernel

theorem rows_42 (j : Nat) (lo : 42≤j) (hi : j<56) : rowScore j=(expected j:Int) := by
  by_cases h49 : j<49
  · by_cases h45 : j<45
    · by_cases h43 : j<43
      · exact chunk_at 42 1 step_42 j (by omega) (by omega)
      · by_cases h44 : j<44
        · exact chunk_at 43 1 step_43 j (by omega) (by omega)
        · exact chunk_at 44 1 step_44 j (by omega) (by omega)
    · by_cases h47 : j<47
      · by_cases h46 : j<46
        · exact chunk_at 45 1 step_45 j (by omega) (by omega)
        · exact chunk_at 46 1 step_46 j (by omega) (by omega)
      · by_cases h48 : j<48
        · exact chunk_at 47 1 step_47 j (by omega) (by omega)
        · exact chunk_at 48 1 step_48 j (by omega) (by omega)
  · by_cases h52 : j<52
    · by_cases h50 : j<50
      · exact chunk_at 49 1 step_49 j (by omega) (by omega)
      · by_cases h51 : j<51
        · exact chunk_at 50 1 step_50 j (by omega) (by omega)
        · exact chunk_at 51 1 step_51 j (by omega) (by omega)
    · by_cases h54 : j<54
      · by_cases h53 : j<53
        · exact chunk_at 52 1 step_52 j (by omega) (by omega)
        · exact chunk_at 53 1 step_53 j (by omega) (by omega)
      · by_cases h55 : j<55
        · exact chunk_at 54 1 step_54 j (by omega) (by omega)
        · exact chunk_at 55 1 step_55 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_42
