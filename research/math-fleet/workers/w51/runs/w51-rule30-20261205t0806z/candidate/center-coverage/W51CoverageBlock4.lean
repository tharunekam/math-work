import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 45056 through age 53248. -/

namespace W51.CenterCoverage.Block4
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step32 : Good 32 := by decide +kernel
theorem step33 : Good 33 := by decide +kernel
theorem step34 : Good 34 := by decide +kernel
theorem step35 : Good 35 := by decide +kernel
theorem step36 : Good 36 := by decide +kernel
theorem step37 : Good 37 := by decide +kernel
theorem step38 : Good 38 := by decide +kernel
theorem step39 : Good 39 := by decide +kernel

#print axioms step32
#print axioms step33
#print axioms step34
#print axioms step35
#print axioms step36
#print axioms step37
#print axioms step38
#print axioms step39
end W51.CenterCoverage.Block4
