import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 36864 through age 45056. -/

namespace W51.CenterCoverage.Block3
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step24 : Good 24 := by decide +kernel
theorem step25 : Good 25 := by decide +kernel
theorem step26 : Good 26 := by decide +kernel
theorem step27 : Good 27 := by decide +kernel
theorem step28 : Good 28 := by decide +kernel
theorem step29 : Good 29 := by decide +kernel
theorem step30 : Good 30 := by decide +kernel
theorem step31 : Good 31 := by decide +kernel

#print axioms step24
#print axioms step25
#print axioms step26
#print axioms step27
#print axioms step28
#print axioms step29
#print axioms step30
#print axioms step31
end W51.CenterCoverage.Block3
