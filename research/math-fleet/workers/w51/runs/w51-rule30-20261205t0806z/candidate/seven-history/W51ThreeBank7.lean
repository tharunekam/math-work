import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 56 through 63. -/

namespace W51.ThreeWitness.Bank7
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page56 : Page 56 := by decide +kernel
theorem page57 : Page 57 := by decide +kernel
theorem page58 : Page 58 := by decide +kernel
theorem page59 : Page 59 := by decide +kernel
theorem page60 : Page 60 := by decide +kernel
theorem page61 : Page 61 := by decide +kernel
theorem page62 : Page 62 := by decide +kernel

#print axioms page56
#print axioms page57
#print axioms page58
#print axioms page59
#print axioms page60
#print axioms page61
#print axioms page62
end W51.ThreeWitness.Bank7
