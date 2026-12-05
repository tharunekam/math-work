import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 75230 through age 79326. -/

namespace W51.CenterCoverage.Block9
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step72 : Good 72 := by decide +kernel
theorem step73 : Good 73 := by decide +kernel
theorem step74 : Good 74 := by decide +kernel
theorem step75 : Good 75 := by decide +kernel
theorem step76 : Good 76 := by decide +kernel
theorem step77 : Good 77 := by decide +kernel
theorem step78 : Good 78 := by decide +kernel
theorem step79 : Good 79 := by decide +kernel

#print axioms step72
#print axioms step73
#print axioms step74
#print axioms step75
#print axioms step76
#print axioms step77
#print axioms step78
#print axioms step79
end W51.CenterCoverage.Block9
