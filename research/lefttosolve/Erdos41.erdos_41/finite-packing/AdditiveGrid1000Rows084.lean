module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_84 : verifyChunk 84 1=true := by decide +kernel
private theorem step_85 : verifyChunk 85 1=true := by decide +kernel
private theorem step_86 : verifyChunk 86 1=true := by decide +kernel
private theorem step_87 : verifyChunk 87 1=true := by decide +kernel
private theorem step_88 : verifyChunk 88 1=true := by decide +kernel
private theorem step_89 : verifyChunk 89 1=true := by decide +kernel
private theorem step_90 : verifyChunk 90 1=true := by decide +kernel
private theorem step_91 : verifyChunk 91 1=true := by decide +kernel
private theorem step_92 : verifyChunk 92 1=true := by decide +kernel
private theorem step_93 : verifyChunk 93 1=true := by decide +kernel
private theorem step_94 : verifyChunk 94 1=true := by decide +kernel
private theorem step_95 : verifyChunk 95 1=true := by decide +kernel
private theorem step_96 : verifyChunk 96 1=true := by decide +kernel
private theorem step_97 : verifyChunk 97 1=true := by decide +kernel

theorem rows_84 (j : Nat) (lo : 84≤j) (hi : j<98) : rowScore j=(expected j:Int) := by
  by_cases h91 : j<91
  · by_cases h87 : j<87
    · by_cases h85 : j<85
      · exact chunk_at 84 1 step_84 j (by omega) (by omega)
      · by_cases h86 : j<86
        · exact chunk_at 85 1 step_85 j (by omega) (by omega)
        · exact chunk_at 86 1 step_86 j (by omega) (by omega)
    · by_cases h89 : j<89
      · by_cases h88 : j<88
        · exact chunk_at 87 1 step_87 j (by omega) (by omega)
        · exact chunk_at 88 1 step_88 j (by omega) (by omega)
      · by_cases h90 : j<90
        · exact chunk_at 89 1 step_89 j (by omega) (by omega)
        · exact chunk_at 90 1 step_90 j (by omega) (by omega)
  · by_cases h94 : j<94
    · by_cases h92 : j<92
      · exact chunk_at 91 1 step_91 j (by omega) (by omega)
      · by_cases h93 : j<93
        · exact chunk_at 92 1 step_92 j (by omega) (by omega)
        · exact chunk_at 93 1 step_93 j (by omega) (by omega)
    · by_cases h96 : j<96
      · by_cases h95 : j<95
        · exact chunk_at 94 1 step_94 j (by omega) (by omega)
        · exact chunk_at 95 1 step_95 j (by omega) (by omega)
      · by_cases h97 : j<97
        · exact chunk_at 96 1 step_96 j (by omega) (by omega)
        · exact chunk_at 97 1 step_97 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_84
