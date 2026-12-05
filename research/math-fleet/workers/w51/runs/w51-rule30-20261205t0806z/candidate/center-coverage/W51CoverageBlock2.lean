import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 28672 through age 36864. -/

namespace W51.CenterCoverage.Block2
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step16 : Good 16 := by decide +kernel
theorem step17 : Good 17 := by decide +kernel
theorem step18 : Good 18 := by decide +kernel
theorem step19 : Good 19 := by decide +kernel
theorem step20 : Good 20 := by decide +kernel
theorem step21 : Good 21 := by decide +kernel
theorem step22 : Good 22 := by decide +kernel
theorem step23 : Good 23 := by decide +kernel

#print axioms step16
#print axioms step17
#print axioms step18
#print axioms step19
#print axioms step20
#print axioms step21
#print axioms step22
#print axioms step23
end W51.CenterCoverage.Block2
