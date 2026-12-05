import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 8 through 15. -/

namespace W51.ThreeWitness.Bank1
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page8 : Page 8 := by decide +kernel
theorem page9 : Page 9 := by decide +kernel
theorem page10 : Page 10 := by decide +kernel
theorem page11 : Page 11 := by decide +kernel
theorem page12 : Page 12 := by decide +kernel
theorem page13 : Page 13 := by decide +kernel
theorem page14 : Page 14 := by decide +kernel
theorem page15 : Page 15 := by decide +kernel

#print axioms page8
#print axioms page9
#print axioms page10
#print axioms page11
#print axioms page12
#print axioms page13
#print axioms page14
#print axioms page15
end W51.ThreeWitness.Bank1
