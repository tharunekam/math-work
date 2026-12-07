module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_308 : verifyChunk 308 1=true := by decide +kernel
private theorem step_309 : verifyChunk 309 1=true := by decide +kernel
private theorem step_310 : verifyChunk 310 1=true := by decide +kernel
private theorem step_311 : verifyChunk 311 1=true := by decide +kernel
private theorem step_312 : verifyChunk 312 1=true := by decide +kernel
private theorem step_313 : verifyChunk 313 1=true := by decide +kernel
private theorem step_314 : verifyChunk 314 1=true := by decide +kernel
private theorem step_315 : verifyChunk 315 1=true := by decide +kernel
private theorem step_316 : verifyChunk 316 1=true := by decide +kernel
private theorem step_317 : verifyChunk 317 1=true := by decide +kernel
private theorem step_318 : verifyChunk 318 1=true := by decide +kernel
private theorem step_319 : verifyChunk 319 1=true := by decide +kernel
private theorem step_320 : verifyChunk 320 1=true := by decide +kernel
private theorem step_321 : verifyChunk 321 1=true := by decide +kernel

theorem rows_308 (j : Nat) (lo : 308≤j) (hi : j<322) : rowScore j=(expected j:Int) := by
  by_cases h315 : j<315
  · by_cases h311 : j<311
    · by_cases h309 : j<309
      · exact chunk_at 308 1 step_308 j (by omega) (by omega)
      · by_cases h310 : j<310
        · exact chunk_at 309 1 step_309 j (by omega) (by omega)
        · exact chunk_at 310 1 step_310 j (by omega) (by omega)
    · by_cases h313 : j<313
      · by_cases h312 : j<312
        · exact chunk_at 311 1 step_311 j (by omega) (by omega)
        · exact chunk_at 312 1 step_312 j (by omega) (by omega)
      · by_cases h314 : j<314
        · exact chunk_at 313 1 step_313 j (by omega) (by omega)
        · exact chunk_at 314 1 step_314 j (by omega) (by omega)
  · by_cases h318 : j<318
    · by_cases h316 : j<316
      · exact chunk_at 315 1 step_315 j (by omega) (by omega)
      · by_cases h317 : j<317
        · exact chunk_at 316 1 step_316 j (by omega) (by omega)
        · exact chunk_at 317 1 step_317 j (by omega) (by omega)
    · by_cases h320 : j<320
      · by_cases h319 : j<319
        · exact chunk_at 318 1 step_318 j (by omega) (by omega)
        · exact chunk_at 319 1 step_319 j (by omega) (by omega)
      · by_cases h321 : j<321
        · exact chunk_at 320 1 step_320 j (by omega) (by omega)
        · exact chunk_at 321 1 step_321 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_308
