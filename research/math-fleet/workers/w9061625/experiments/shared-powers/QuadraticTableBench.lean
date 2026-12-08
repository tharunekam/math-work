import ProofDataCore
import PackedCountsCore
import ChunkKernel
import QuadraticPowerTable

open PartitionPrimeData PartitionPrimeCertificate A239207Counts
namespace QuadraticTableBench

private def quicker (n : Nat) : Bool :=
  let row := witnessRow n
  let N := expression pValue qValue n row.k
  0 < row.k && row.k ≤ n &&
    (if row.ordinaryIndex = 0 then plusValidTable N row.D (cayley N row.D row.v) row.factors
     else primeValue (row.ordinaryIndex-1) == N)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastTop : checkBlock quicker 1001 8 124 = true := by
  apply coverEight _ _ (s := 1) (by decide) <;> decide +kernel

end QuadraticTableBench
