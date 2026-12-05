import W51CoverageChain

/-! Kernel evaluations of the actual packed scan from age 67584 through age 71645. -/

namespace W51.CenterCoverage.Block7
open W51.CenterCoverage.Chain

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

theorem step56 : Good 56 := by decide +kernel
theorem step57 : Good 57 := by decide +kernel
theorem step58 : Good 58 := by decide +kernel
theorem step59 : Good 59 := by decide +kernel
theorem step60 : Good 60 := by decide +kernel
theorem step61 : Good 61 := by decide +kernel
theorem step62 : Good 62 := by decide +kernel
theorem step63 : Good 63 := by decide +kernel

#print axioms step56
#print axioms step57
#print axioms step58
#print axioms step59
#print axioms step60
#print axioms step61
#print axioms step62
#print axioms step63
end W51.CenterCoverage.Block7
