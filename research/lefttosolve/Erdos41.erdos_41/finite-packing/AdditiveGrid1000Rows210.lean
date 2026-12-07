module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_210 : verifyChunk 210 1=true := by decide +kernel
private theorem step_211 : verifyChunk 211 1=true := by decide +kernel
private theorem step_212 : verifyChunk 212 1=true := by decide +kernel
private theorem step_213 : verifyChunk 213 1=true := by decide +kernel
private theorem step_214 : verifyChunk 214 1=true := by decide +kernel
private theorem step_215 : verifyChunk 215 1=true := by decide +kernel
private theorem step_216 : verifyChunk 216 1=true := by decide +kernel
private theorem step_217 : verifyChunk 217 1=true := by decide +kernel
private theorem step_218 : verifyChunk 218 1=true := by decide +kernel
private theorem step_219 : verifyChunk 219 1=true := by decide +kernel
private theorem step_220 : verifyChunk 220 1=true := by decide +kernel
private theorem step_221 : verifyChunk 221 1=true := by decide +kernel
private theorem step_222 : verifyChunk 222 1=true := by decide +kernel
private theorem step_223 : verifyChunk 223 1=true := by decide +kernel

theorem rows_210 (j : Nat) (lo : 210≤j) (hi : j<224) : rowScore j=(expected j:Int) := by
  by_cases h217 : j<217
  · by_cases h213 : j<213
    · by_cases h211 : j<211
      · exact chunk_at 210 1 step_210 j (by omega) (by omega)
      · by_cases h212 : j<212
        · exact chunk_at 211 1 step_211 j (by omega) (by omega)
        · exact chunk_at 212 1 step_212 j (by omega) (by omega)
    · by_cases h215 : j<215
      · by_cases h214 : j<214
        · exact chunk_at 213 1 step_213 j (by omega) (by omega)
        · exact chunk_at 214 1 step_214 j (by omega) (by omega)
      · by_cases h216 : j<216
        · exact chunk_at 215 1 step_215 j (by omega) (by omega)
        · exact chunk_at 216 1 step_216 j (by omega) (by omega)
  · by_cases h220 : j<220
    · by_cases h218 : j<218
      · exact chunk_at 217 1 step_217 j (by omega) (by omega)
      · by_cases h219 : j<219
        · exact chunk_at 218 1 step_218 j (by omega) (by omega)
        · exact chunk_at 219 1 step_219 j (by omega) (by omega)
    · by_cases h222 : j<222
      · by_cases h221 : j<221
        · exact chunk_at 220 1 step_220 j (by omega) (by omega)
        · exact chunk_at 221 1 step_221 j (by omega) (by omega)
      · by_cases h223 : j<223
        · exact chunk_at 222 1 step_222 j (by omega) (by omega)
        · exact chunk_at 223 1 step_223 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_210
