import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 61440 through age 67584. -/

namespace W51.CenterCoverage.Block6
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step48 : Good 48 := by decide +kernel
theorem step49 : Good 49 := by decide +kernel
theorem step50 : Good 50 := by decide +kernel
theorem step51 : Good 51 := by decide +kernel
theorem step52 : Good 52 := by decide +kernel
theorem step53 : Good 53 := by decide +kernel
theorem step54 : Good 54 := by decide +kernel
theorem step55 : Good 55 := by decide +kernel

#print axioms step48
#print axioms step49
#print axioms step50
#print axioms step51
#print axioms step52
#print axioms step53
#print axioms step54
#print axioms step55
end W51.CenterCoverage.Block6
