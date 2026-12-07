module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_378 : verifyChunk 378 1=true := by decide +kernel
private theorem step_379 : verifyChunk 379 1=true := by decide +kernel
private theorem step_380 : verifyChunk 380 1=true := by decide +kernel
private theorem step_381 : verifyChunk 381 1=true := by decide +kernel
private theorem step_382 : verifyChunk 382 1=true := by decide +kernel
private theorem step_383 : verifyChunk 383 1=true := by decide +kernel
private theorem step_384 : verifyChunk 384 1=true := by decide +kernel
private theorem step_385 : verifyChunk 385 1=true := by decide +kernel
private theorem step_386 : verifyChunk 386 1=true := by decide +kernel
private theorem step_387 : verifyChunk 387 1=true := by decide +kernel
private theorem step_388 : verifyChunk 388 1=true := by decide +kernel
private theorem step_389 : verifyChunk 389 1=true := by decide +kernel
private theorem step_390 : verifyChunk 390 1=true := by decide +kernel
private theorem step_391 : verifyChunk 391 1=true := by decide +kernel

theorem rows_378 (j : Nat) (lo : 378≤j) (hi : j<392) : rowScore j=(expected j:Int) := by
  by_cases h385 : j<385
  · by_cases h381 : j<381
    · by_cases h379 : j<379
      · exact chunk_at 378 1 step_378 j (by omega) (by omega)
      · by_cases h380 : j<380
        · exact chunk_at 379 1 step_379 j (by omega) (by omega)
        · exact chunk_at 380 1 step_380 j (by omega) (by omega)
    · by_cases h383 : j<383
      · by_cases h382 : j<382
        · exact chunk_at 381 1 step_381 j (by omega) (by omega)
        · exact chunk_at 382 1 step_382 j (by omega) (by omega)
      · by_cases h384 : j<384
        · exact chunk_at 383 1 step_383 j (by omega) (by omega)
        · exact chunk_at 384 1 step_384 j (by omega) (by omega)
  · by_cases h388 : j<388
    · by_cases h386 : j<386
      · exact chunk_at 385 1 step_385 j (by omega) (by omega)
      · by_cases h387 : j<387
        · exact chunk_at 386 1 step_386 j (by omega) (by omega)
        · exact chunk_at 387 1 step_387 j (by omega) (by omega)
    · by_cases h390 : j<390
      · by_cases h389 : j<389
        · exact chunk_at 388 1 step_388 j (by omega) (by omega)
        · exact chunk_at 389 1 step_389 j (by omega) (by omega)
      · by_cases h391 : j<391
        · exact chunk_at 390 1 step_390 j (by omega) (by omega)
        · exact chunk_at 391 1 step_391 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_378
