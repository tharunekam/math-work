module
prelude
public import AdditiveGrid1000Data

@[expose] public section
namespace Erdos41.AdditiveGrid1000Data
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

private theorem step_406 : verifyChunk 406 1=true := by decide +kernel
private theorem step_407 : verifyChunk 407 1=true := by decide +kernel
private theorem step_408 : verifyChunk 408 1=true := by decide +kernel
private theorem step_409 : verifyChunk 409 1=true := by decide +kernel
private theorem step_410 : verifyChunk 410 1=true := by decide +kernel
private theorem step_411 : verifyChunk 411 1=true := by decide +kernel
private theorem step_412 : verifyChunk 412 1=true := by decide +kernel
private theorem step_413 : verifyChunk 413 1=true := by decide +kernel
private theorem step_414 : verifyChunk 414 1=true := by decide +kernel
private theorem step_415 : verifyChunk 415 1=true := by decide +kernel
private theorem step_416 : verifyChunk 416 1=true := by decide +kernel
private theorem step_417 : verifyChunk 417 1=true := by decide +kernel
private theorem step_418 : verifyChunk 418 1=true := by decide +kernel
private theorem step_419 : verifyChunk 419 1=true := by decide +kernel

theorem rows_406 (j : Nat) (lo : 406≤j) (hi : j<420) : rowScore j=(expected j:Int) := by
  by_cases h413 : j<413
  · by_cases h409 : j<409
    · by_cases h407 : j<407
      · exact chunk_at 406 1 step_406 j (by omega) (by omega)
      · by_cases h408 : j<408
        · exact chunk_at 407 1 step_407 j (by omega) (by omega)
        · exact chunk_at 408 1 step_408 j (by omega) (by omega)
    · by_cases h411 : j<411
      · by_cases h410 : j<410
        · exact chunk_at 409 1 step_409 j (by omega) (by omega)
        · exact chunk_at 410 1 step_410 j (by omega) (by omega)
      · by_cases h412 : j<412
        · exact chunk_at 411 1 step_411 j (by omega) (by omega)
        · exact chunk_at 412 1 step_412 j (by omega) (by omega)
  · by_cases h416 : j<416
    · by_cases h414 : j<414
      · exact chunk_at 413 1 step_413 j (by omega) (by omega)
      · by_cases h415 : j<415
        · exact chunk_at 414 1 step_414 j (by omega) (by omega)
        · exact chunk_at 415 1 step_415 j (by omega) (by omega)
    · by_cases h418 : j<418
      · by_cases h417 : j<417
        · exact chunk_at 416 1 step_416 j (by omega) (by omega)
        · exact chunk_at 417 1 step_417 j (by omega) (by omega)
      · by_cases h419 : j<419
        · exact chunk_at 418 1 step_418 j (by omega) (by omega)
        · exact chunk_at 419 1 step_419 j (by omega) (by omega)

end Erdos41.AdditiveGrid1000Data
#print axioms Erdos41.AdditiveGrid1000Data.rows_406
