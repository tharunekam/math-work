import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 91614 through age 95710. -/

namespace W51.CenterCoverage.Block13
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step104 : Good 104 := by decide +kernel
theorem step105 : Good 105 := by decide +kernel
theorem step106 : Good 106 := by decide +kernel
theorem step107 : Good 107 := by decide +kernel
theorem step108 : Good 108 := by decide +kernel
theorem step109 : Good 109 := by decide +kernel
theorem step110 : Good 110 := by decide +kernel
theorem step111 : Good 111 := by decide +kernel

#print axioms step104
#print axioms step105
#print axioms step106
#print axioms step107
#print axioms step108
#print axioms step109
#print axioms step110
#print axioms step111
end W51.CenterCoverage.Block13
