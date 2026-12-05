import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 95710 through age 99806. -/

namespace W51.CenterCoverage.Block14
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step112 : Good 112 := by decide +kernel
theorem step113 : Good 113 := by decide +kernel
theorem step114 : Good 114 := by decide +kernel
theorem step115 : Good 115 := by decide +kernel
theorem step116 : Good 116 := by decide +kernel
theorem step117 : Good 117 := by decide +kernel
theorem step118 : Good 118 := by decide +kernel
theorem step119 : Good 119 := by decide +kernel

#print axioms step112
#print axioms step113
#print axioms step114
#print axioms step115
#print axioms step116
#print axioms step117
#print axioms step118
#print axioms step119
end W51.CenterCoverage.Block14
