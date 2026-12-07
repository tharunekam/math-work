module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_140 : verifyChunk 140 1=true := by decide +kernel
private theorem step_141 : verifyChunk 141 1=true := by decide +kernel
private theorem step_142 : verifyChunk 142 1=true := by decide +kernel
private theorem step_143 : verifyChunk 143 1=true := by decide +kernel
private theorem step_144 : verifyChunk 144 1=true := by decide +kernel
private theorem step_145 : verifyChunk 145 1=true := by decide +kernel
private theorem step_146 : verifyChunk 146 1=true := by decide +kernel
private theorem step_147 : verifyChunk 147 1=true := by decide +kernel
private theorem step_148 : verifyChunk 148 1=true := by decide +kernel
private theorem step_149 : verifyChunk 149 1=true := by decide +kernel
private theorem step_150 : verifyChunk 150 1=true := by decide +kernel
private theorem step_151 : verifyChunk 151 1=true := by decide +kernel
private theorem step_152 : verifyChunk 152 1=true := by decide +kernel
private theorem step_153 : verifyChunk 153 1=true := by decide +kernel

theorem rows_140 (j : Nat) (lo : 140≤j) (hi : j<154) : rowScore j=(expected j:Int) := by
  by_cases h147 : j<147
  · by_cases h143 : j<143
    · by_cases h141 : j<141
      · exact chunk_at 140 1 step_140 j (by omega) (by omega)
      · by_cases h142 : j<142
        · exact chunk_at 141 1 step_141 j (by omega) (by omega)
        · exact chunk_at 142 1 step_142 j (by omega) (by omega)
    · by_cases h145 : j<145
      · by_cases h144 : j<144
        · exact chunk_at 143 1 step_143 j (by omega) (by omega)
        · exact chunk_at 144 1 step_144 j (by omega) (by omega)
      · by_cases h146 : j<146
        · exact chunk_at 145 1 step_145 j (by omega) (by omega)
        · exact chunk_at 146 1 step_146 j (by omega) (by omega)
  · by_cases h150 : j<150
    · by_cases h148 : j<148
      · exact chunk_at 147 1 step_147 j (by omega) (by omega)
      · by_cases h149 : j<149
        · exact chunk_at 148 1 step_148 j (by omega) (by omega)
        · exact chunk_at 149 1 step_149 j (by omega) (by omega)
    · by_cases h152 : j<152
      · by_cases h151 : j<151
        · exact chunk_at 150 1 step_150 j (by omega) (by omega)
        · exact chunk_at 151 1 step_151 j (by omega) (by omega)
      · by_cases h153 : j<153
        · exact chunk_at 152 1 step_152 j (by omega) (by omega)
        · exact chunk_at 153 1 step_153 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_140
