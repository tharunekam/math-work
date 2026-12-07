module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_112 : verifyChunk 112 1=true := by decide +kernel
private theorem step_113 : verifyChunk 113 1=true := by decide +kernel
private theorem step_114 : verifyChunk 114 1=true := by decide +kernel
private theorem step_115 : verifyChunk 115 1=true := by decide +kernel
private theorem step_116 : verifyChunk 116 1=true := by decide +kernel
private theorem step_117 : verifyChunk 117 1=true := by decide +kernel
private theorem step_118 : verifyChunk 118 1=true := by decide +kernel
private theorem step_119 : verifyChunk 119 1=true := by decide +kernel
private theorem step_120 : verifyChunk 120 1=true := by decide +kernel
private theorem step_121 : verifyChunk 121 1=true := by decide +kernel
private theorem step_122 : verifyChunk 122 1=true := by decide +kernel
private theorem step_123 : verifyChunk 123 1=true := by decide +kernel
private theorem step_124 : verifyChunk 124 1=true := by decide +kernel
private theorem step_125 : verifyChunk 125 1=true := by decide +kernel

theorem rows_112 (j : Nat) (lo : 112≤j) (hi : j<126) : rowScore j=(expected j:Int) := by
  by_cases h119 : j<119
  · by_cases h115 : j<115
    · by_cases h113 : j<113
      · exact chunk_at 112 1 step_112 j (by omega) (by omega)
      · by_cases h114 : j<114
        · exact chunk_at 113 1 step_113 j (by omega) (by omega)
        · exact chunk_at 114 1 step_114 j (by omega) (by omega)
    · by_cases h117 : j<117
      · by_cases h116 : j<116
        · exact chunk_at 115 1 step_115 j (by omega) (by omega)
        · exact chunk_at 116 1 step_116 j (by omega) (by omega)
      · by_cases h118 : j<118
        · exact chunk_at 117 1 step_117 j (by omega) (by omega)
        · exact chunk_at 118 1 step_118 j (by omega) (by omega)
  · by_cases h122 : j<122
    · by_cases h120 : j<120
      · exact chunk_at 119 1 step_119 j (by omega) (by omega)
      · by_cases h121 : j<121
        · exact chunk_at 120 1 step_120 j (by omega) (by omega)
        · exact chunk_at 121 1 step_121 j (by omega) (by omega)
    · by_cases h124 : j<124
      · by_cases h123 : j<123
        · exact chunk_at 122 1 step_122 j (by omega) (by omega)
        · exact chunk_at 123 1 step_123 j (by omega) (by omega)
      · by_cases h125 : j<125
        · exact chunk_at 124 1 step_124 j (by omega) (by omega)
        · exact chunk_at 125 1 step_125 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_112
