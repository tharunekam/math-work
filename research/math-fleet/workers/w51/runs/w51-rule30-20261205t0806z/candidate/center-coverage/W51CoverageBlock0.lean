import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 0 through age 16384. -/

namespace W51.CenterCoverage.Block0
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step0 : Good 0 := by decide +kernel
theorem step1 : Good 1 := by decide +kernel
theorem step2 : Good 2 := by decide +kernel
theorem step3 : Good 3 := by decide +kernel
theorem step4 : Good 4 := by decide +kernel
theorem step5 : Good 5 := by decide +kernel
theorem step6 : Good 6 := by decide +kernel
theorem step7 : Good 7 := by decide +kernel

#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
end W51.CenterCoverage.Block0
