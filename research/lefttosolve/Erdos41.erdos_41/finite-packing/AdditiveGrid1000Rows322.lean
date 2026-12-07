module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_322 : verifyChunk 322 1=true := by decide +kernel
private theorem step_323 : verifyChunk 323 1=true := by decide +kernel
private theorem step_324 : verifyChunk 324 1=true := by decide +kernel
private theorem step_325 : verifyChunk 325 1=true := by decide +kernel
private theorem step_326 : verifyChunk 326 1=true := by decide +kernel
private theorem step_327 : verifyChunk 327 1=true := by decide +kernel
private theorem step_328 : verifyChunk 328 1=true := by decide +kernel
private theorem step_329 : verifyChunk 329 1=true := by decide +kernel
private theorem step_330 : verifyChunk 330 1=true := by decide +kernel
private theorem step_331 : verifyChunk 331 1=true := by decide +kernel
private theorem step_332 : verifyChunk 332 1=true := by decide +kernel
private theorem step_333 : verifyChunk 333 1=true := by decide +kernel
private theorem step_334 : verifyChunk 334 1=true := by decide +kernel
private theorem step_335 : verifyChunk 335 1=true := by decide +kernel

theorem rows_322 (j : Nat) (lo : 322≤j) (hi : j<336) : rowScore j=(expected j:Int) := by
  by_cases h329 : j<329
  · by_cases h325 : j<325
    · by_cases h323 : j<323
      · exact chunk_at 322 1 step_322 j (by omega) (by omega)
      · by_cases h324 : j<324
        · exact chunk_at 323 1 step_323 j (by omega) (by omega)
        · exact chunk_at 324 1 step_324 j (by omega) (by omega)
    · by_cases h327 : j<327
      · by_cases h326 : j<326
        · exact chunk_at 325 1 step_325 j (by omega) (by omega)
        · exact chunk_at 326 1 step_326 j (by omega) (by omega)
      · by_cases h328 : j<328
        · exact chunk_at 327 1 step_327 j (by omega) (by omega)
        · exact chunk_at 328 1 step_328 j (by omega) (by omega)
  · by_cases h332 : j<332
    · by_cases h330 : j<330
      · exact chunk_at 329 1 step_329 j (by omega) (by omega)
      · by_cases h331 : j<331
        · exact chunk_at 330 1 step_330 j (by omega) (by omega)
        · exact chunk_at 331 1 step_331 j (by omega) (by omega)
    · by_cases h334 : j<334
      · by_cases h333 : j<333
        · exact chunk_at 332 1 step_332 j (by omega) (by omega)
        · exact chunk_at 333 1 step_333 j (by omega) (by omega)
      · by_cases h335 : j<335
        · exact chunk_at 334 1 step_334 j (by omega) (by omega)
        · exact chunk_at 335 1 step_335 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_322
