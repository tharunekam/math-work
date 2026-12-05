import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 16384 through age 28672. -/

namespace W51.CenterCoverage.Block1
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step8 : Good 8 := by decide +kernel
theorem step9 : Good 9 := by decide +kernel
theorem step10 : Good 10 := by decide +kernel
theorem step11 : Good 11 := by decide +kernel
theorem step12 : Good 12 := by decide +kernel
theorem step13 : Good 13 := by decide +kernel
theorem step14 : Good 14 := by decide +kernel
theorem step15 : Good 15 := by decide +kernel

#print axioms step8
#print axioms step9
#print axioms step10
#print axioms step11
#print axioms step12
#print axioms step13
#print axioms step14
#print axioms step15
end W51.CenterCoverage.Block1
