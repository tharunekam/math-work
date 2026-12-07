module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_56 : verifyChunk 56 1=true := by decide +kernel
private theorem step_57 : verifyChunk 57 1=true := by decide +kernel
private theorem step_58 : verifyChunk 58 1=true := by decide +kernel
private theorem step_59 : verifyChunk 59 1=true := by decide +kernel
private theorem step_60 : verifyChunk 60 1=true := by decide +kernel
private theorem step_61 : verifyChunk 61 1=true := by decide +kernel
private theorem step_62 : verifyChunk 62 1=true := by decide +kernel
private theorem step_63 : verifyChunk 63 1=true := by decide +kernel
private theorem step_64 : verifyChunk 64 1=true := by decide +kernel
private theorem step_65 : verifyChunk 65 1=true := by decide +kernel
private theorem step_66 : verifyChunk 66 1=true := by decide +kernel
private theorem step_67 : verifyChunk 67 1=true := by decide +kernel
private theorem step_68 : verifyChunk 68 1=true := by decide +kernel
private theorem step_69 : verifyChunk 69 1=true := by decide +kernel

theorem rows_56 (j : Nat) (lo : 56≤j) (hi : j<70) : rowScore j=(expected j:Int) := by
  by_cases h63 : j<63
  · by_cases h59 : j<59
    · by_cases h57 : j<57
      · exact chunk_at 56 1 step_56 j (by omega) (by omega)
      · by_cases h58 : j<58
        · exact chunk_at 57 1 step_57 j (by omega) (by omega)
        · exact chunk_at 58 1 step_58 j (by omega) (by omega)
    · by_cases h61 : j<61
      · by_cases h60 : j<60
        · exact chunk_at 59 1 step_59 j (by omega) (by omega)
        · exact chunk_at 60 1 step_60 j (by omega) (by omega)
      · by_cases h62 : j<62
        · exact chunk_at 61 1 step_61 j (by omega) (by omega)
        · exact chunk_at 62 1 step_62 j (by omega) (by omega)
  · by_cases h66 : j<66
    · by_cases h64 : j<64
      · exact chunk_at 63 1 step_63 j (by omega) (by omega)
      · by_cases h65 : j<65
        · exact chunk_at 64 1 step_64 j (by omega) (by omega)
        · exact chunk_at 65 1 step_65 j (by omega) (by omega)
    · by_cases h68 : j<68
      · by_cases h67 : j<67
        · exact chunk_at 66 1 step_66 j (by omega) (by omega)
        · exact chunk_at 67 1 step_67 j (by omega) (by omega)
      · by_cases h69 : j<69
        · exact chunk_at 68 1 step_68 j (by omega) (by omega)
        · exact chunk_at 69 1 step_69 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_56
