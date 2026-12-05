import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 83422 through age 87518. -/

namespace W51.CenterCoverage.Block11
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step88 : Good 88 := by decide +kernel
theorem step89 : Good 89 := by decide +kernel
theorem step90 : Good 90 := by decide +kernel
theorem step91 : Good 91 := by decide +kernel
theorem step92 : Good 92 := by decide +kernel
theorem step93 : Good 93 := by decide +kernel
theorem step94 : Good 94 := by decide +kernel
theorem step95 : Good 95 := by decide +kernel

#print axioms step88
#print axioms step89
#print axioms step90
#print axioms step91
#print axioms step92
#print axioms step93
#print axioms step94
#print axioms step95
end W51.CenterCoverage.Block11
