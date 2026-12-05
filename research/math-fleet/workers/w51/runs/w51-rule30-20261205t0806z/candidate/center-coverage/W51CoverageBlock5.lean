import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 53248 through age 61440. -/

namespace W51.CenterCoverage.Block5
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step40 : Good 40 := by decide +kernel
theorem step41 : Good 41 := by decide +kernel
theorem step42 : Good 42 := by decide +kernel
theorem step43 : Good 43 := by decide +kernel
theorem step44 : Good 44 := by decide +kernel
theorem step45 : Good 45 := by decide +kernel
theorem step46 : Good 46 := by decide +kernel
theorem step47 : Good 47 := by decide +kernel

#print axioms step40
#print axioms step41
#print axioms step42
#print axioms step43
#print axioms step44
#print axioms step45
#print axioms step46
#print axioms step47
end W51.CenterCoverage.Block5
