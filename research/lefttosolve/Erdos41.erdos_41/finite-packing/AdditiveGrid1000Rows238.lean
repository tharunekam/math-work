module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_238 : verifyChunk 238 1=true := by decide +kernel
private theorem step_239 : verifyChunk 239 1=true := by decide +kernel
private theorem step_240 : verifyChunk 240 1=true := by decide +kernel
private theorem step_241 : verifyChunk 241 1=true := by decide +kernel
private theorem step_242 : verifyChunk 242 1=true := by decide +kernel
private theorem step_243 : verifyChunk 243 1=true := by decide +kernel
private theorem step_244 : verifyChunk 244 1=true := by decide +kernel
private theorem step_245 : verifyChunk 245 1=true := by decide +kernel
private theorem step_246 : verifyChunk 246 1=true := by decide +kernel
private theorem step_247 : verifyChunk 247 1=true := by decide +kernel
private theorem step_248 : verifyChunk 248 1=true := by decide +kernel
private theorem step_249 : verifyChunk 249 1=true := by decide +kernel
private theorem step_250 : verifyChunk 250 1=true := by decide +kernel
private theorem step_251 : verifyChunk 251 1=true := by decide +kernel

theorem rows_238 (j : Nat) (lo : 238≤j) (hi : j<252) : rowScore j=(expected j:Int) := by
  by_cases h245 : j<245
  · by_cases h241 : j<241
    · by_cases h239 : j<239
      · exact chunk_at 238 1 step_238 j (by omega) (by omega)
      · by_cases h240 : j<240
        · exact chunk_at 239 1 step_239 j (by omega) (by omega)
        · exact chunk_at 240 1 step_240 j (by omega) (by omega)
    · by_cases h243 : j<243
      · by_cases h242 : j<242
        · exact chunk_at 241 1 step_241 j (by omega) (by omega)
        · exact chunk_at 242 1 step_242 j (by omega) (by omega)
      · by_cases h244 : j<244
        · exact chunk_at 243 1 step_243 j (by omega) (by omega)
        · exact chunk_at 244 1 step_244 j (by omega) (by omega)
  · by_cases h248 : j<248
    · by_cases h246 : j<246
      · exact chunk_at 245 1 step_245 j (by omega) (by omega)
      · by_cases h247 : j<247
        · exact chunk_at 246 1 step_246 j (by omega) (by omega)
        · exact chunk_at 247 1 step_247 j (by omega) (by omega)
    · by_cases h250 : j<250
      · by_cases h249 : j<249
        · exact chunk_at 248 1 step_248 j (by omega) (by omega)
        · exact chunk_at 249 1 step_249 j (by omega) (by omega)
      · by_cases h251 : j<251
        · exact chunk_at 250 1 step_250 j (by omega) (by omega)
        · exact chunk_at 251 1 step_251 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_238
