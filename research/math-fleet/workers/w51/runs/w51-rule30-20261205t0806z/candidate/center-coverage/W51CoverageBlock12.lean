import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 87518 through age 91614. -/

namespace W51.CenterCoverage.Block12
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step96 : Good 96 := by decide +kernel
theorem step97 : Good 97 := by decide +kernel
theorem step98 : Good 98 := by decide +kernel
theorem step99 : Good 99 := by decide +kernel
theorem step100 : Good 100 := by decide +kernel
theorem step101 : Good 101 := by decide +kernel
theorem step102 : Good 102 := by decide +kernel
theorem step103 : Good 103 := by decide +kernel

#print axioms step96
#print axioms step97
#print axioms step98
#print axioms step99
#print axioms step100
#print axioms step101
#print axioms step102
#print axioms step103
end W51.CenterCoverage.Block12
