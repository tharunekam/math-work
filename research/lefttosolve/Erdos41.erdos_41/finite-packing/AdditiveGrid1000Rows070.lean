module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_70 : verifyChunk 70 1=true := by decide +kernel
private theorem step_71 : verifyChunk 71 1=true := by decide +kernel
private theorem step_72 : verifyChunk 72 1=true := by decide +kernel
private theorem step_73 : verifyChunk 73 1=true := by decide +kernel
private theorem step_74 : verifyChunk 74 1=true := by decide +kernel
private theorem step_75 : verifyChunk 75 1=true := by decide +kernel
private theorem step_76 : verifyChunk 76 1=true := by decide +kernel
private theorem step_77 : verifyChunk 77 1=true := by decide +kernel
private theorem step_78 : verifyChunk 78 1=true := by decide +kernel
private theorem step_79 : verifyChunk 79 1=true := by decide +kernel
private theorem step_80 : verifyChunk 80 1=true := by decide +kernel
private theorem step_81 : verifyChunk 81 1=true := by decide +kernel
private theorem step_82 : verifyChunk 82 1=true := by decide +kernel
private theorem step_83 : verifyChunk 83 1=true := by decide +kernel

theorem rows_70 (j : Nat) (lo : 70≤j) (hi : j<84) : rowScore j=(expected j:Int) := by
  by_cases h77 : j<77
  · by_cases h73 : j<73
    · by_cases h71 : j<71
      · exact chunk_at 70 1 step_70 j (by omega) (by omega)
      · by_cases h72 : j<72
        · exact chunk_at 71 1 step_71 j (by omega) (by omega)
        · exact chunk_at 72 1 step_72 j (by omega) (by omega)
    · by_cases h75 : j<75
      · by_cases h74 : j<74
        · exact chunk_at 73 1 step_73 j (by omega) (by omega)
        · exact chunk_at 74 1 step_74 j (by omega) (by omega)
      · by_cases h76 : j<76
        · exact chunk_at 75 1 step_75 j (by omega) (by omega)
        · exact chunk_at 76 1 step_76 j (by omega) (by omega)
  · by_cases h80 : j<80
    · by_cases h78 : j<78
      · exact chunk_at 77 1 step_77 j (by omega) (by omega)
      · by_cases h79 : j<79
        · exact chunk_at 78 1 step_78 j (by omega) (by omega)
        · exact chunk_at 79 1 step_79 j (by omega) (by omega)
    · by_cases h82 : j<82
      · by_cases h81 : j<81
        · exact chunk_at 80 1 step_80 j (by omega) (by omega)
        · exact chunk_at 81 1 step_81 j (by omega) (by omega)
      · by_cases h83 : j<83
        · exact chunk_at 82 1 step_82 j (by omega) (by omega)
        · exact chunk_at 83 1 step_83 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_70
