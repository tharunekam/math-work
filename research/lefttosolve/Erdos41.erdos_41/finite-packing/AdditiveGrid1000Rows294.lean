module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_294 : verifyChunk 294 1=true := by decide +kernel
private theorem step_295 : verifyChunk 295 1=true := by decide +kernel
private theorem step_296 : verifyChunk 296 1=true := by decide +kernel
private theorem step_297 : verifyChunk 297 1=true := by decide +kernel
private theorem step_298 : verifyChunk 298 1=true := by decide +kernel
private theorem step_299 : verifyChunk 299 1=true := by decide +kernel
private theorem step_300 : verifyChunk 300 1=true := by decide +kernel
private theorem step_301 : verifyChunk 301 1=true := by decide +kernel
private theorem step_302 : verifyChunk 302 1=true := by decide +kernel
private theorem step_303 : verifyChunk 303 1=true := by decide +kernel
private theorem step_304 : verifyChunk 304 1=true := by decide +kernel
private theorem step_305 : verifyChunk 305 1=true := by decide +kernel
private theorem step_306 : verifyChunk 306 1=true := by decide +kernel
private theorem step_307 : verifyChunk 307 1=true := by decide +kernel

theorem rows_294 (j : Nat) (lo : 294≤j) (hi : j<308) : rowScore j=(expected j:Int) := by
  by_cases h301 : j<301
  · by_cases h297 : j<297
    · by_cases h295 : j<295
      · exact chunk_at 294 1 step_294 j (by omega) (by omega)
      · by_cases h296 : j<296
        · exact chunk_at 295 1 step_295 j (by omega) (by omega)
        · exact chunk_at 296 1 step_296 j (by omega) (by omega)
    · by_cases h299 : j<299
      · by_cases h298 : j<298
        · exact chunk_at 297 1 step_297 j (by omega) (by omega)
        · exact chunk_at 298 1 step_298 j (by omega) (by omega)
      · by_cases h300 : j<300
        · exact chunk_at 299 1 step_299 j (by omega) (by omega)
        · exact chunk_at 300 1 step_300 j (by omega) (by omega)
  · by_cases h304 : j<304
    · by_cases h302 : j<302
      · exact chunk_at 301 1 step_301 j (by omega) (by omega)
      · by_cases h303 : j<303
        · exact chunk_at 302 1 step_302 j (by omega) (by omega)
        · exact chunk_at 303 1 step_303 j (by omega) (by omega)
    · by_cases h306 : j<306
      · by_cases h305 : j<305
        · exact chunk_at 304 1 step_304 j (by omega) (by omega)
        · exact chunk_at 305 1 step_305 j (by omega) (by omega)
      · by_cases h307 : j<307
        · exact chunk_at 306 1 step_306 j (by omega) (by omega)
        · exact chunk_at 307 1 step_307 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_294
