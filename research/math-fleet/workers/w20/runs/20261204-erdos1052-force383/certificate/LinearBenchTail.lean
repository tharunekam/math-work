import Mathlib

/- Research only: numerical checks of the linear cap, not target acceptance.
   Assemble after CertificateLinear and W20CompositeOracle. -/
namespace FleetCertificate

/-- Exact token order of a nine-occurrence with281 leaf (384 divisors), at
    path [991,6143,7927,8191,24571,131071,1048447,2096893,67108351,2147483647]. -/
def linearBenchLarge : State :=
  ⟨[2147483647, 67108351, 2096893, 24571, 7927, 3, 3, 127, 281], 127, 2147483648⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem linear_bench_large : leafOKLinear W20CompositeOracle.isComposite linearBenchLarge = true := by
  decide +kernel
#print axioms linear_bench_large

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem linear_bench_root : leafOKLinear W20CompositeOracle.isComposite no383Initial = false := by
  decide +kernel
#print axioms linear_bench_root

end FleetCertificate
