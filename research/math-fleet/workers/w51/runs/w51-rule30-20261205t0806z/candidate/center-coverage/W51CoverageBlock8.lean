import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 71645 through age 75230. -/

namespace W51.CenterCoverage.Block8
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step64 : Good 64 := by decide +kernel
theorem step65 : Good 65 := by decide +kernel
theorem step66 : Good 66 := by decide +kernel
theorem step67 : Good 67 := by decide +kernel
theorem step68 : Good 68 := by decide +kernel
theorem step69 : Good 69 := by decide +kernel
theorem step70 : Good 70 := by decide +kernel
theorem step71 : Good 71 := by decide +kernel

#print axioms step64
#print axioms step65
#print axioms step66
#print axioms step67
#print axioms step68
#print axioms step69
#print axioms step70
#print axioms step71
end W51.CenterCoverage.Block8
