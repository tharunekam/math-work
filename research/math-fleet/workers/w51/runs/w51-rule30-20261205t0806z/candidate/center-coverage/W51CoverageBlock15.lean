import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 99806 through age 101071. -/

namespace W51.CenterCoverage.Block15
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step120 : Good 120 := by decide +kernel
theorem step121 : Good 121 := by decide +kernel
theorem step122 : Good 122 := by decide +kernel
theorem step123 : Good 123 := by decide +kernel
theorem step124 : Good 124 := by decide +kernel

#print axioms step120
#print axioms step121
#print axioms step122
#print axioms step123
#print axioms step124
end W51.CenterCoverage.Block15
