import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 79326 through age 83422. -/

namespace W51.CenterCoverage.Block10
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step80 : Good 80 := by decide +kernel
theorem step81 : Good 81 := by decide +kernel
theorem step82 : Good 82 := by decide +kernel
theorem step83 : Good 83 := by decide +kernel
theorem step84 : Good 84 := by decide +kernel
theorem step85 : Good 85 := by decide +kernel
theorem step86 : Good 86 := by decide +kernel
theorem step87 : Good 87 := by decide +kernel

#print axioms step80
#print axioms step81
#print axioms step82
#print axioms step83
#print axioms step84
#print axioms step85
#print axioms step86
#print axioms step87
end W51.CenterCoverage.Block10
