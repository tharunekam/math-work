import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 24 through 31. -/

namespace W51.ThreeWitness.Bank3
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page24 : Page 24 := by decide +kernel
theorem page25 : Page 25 := by decide +kernel
theorem page26 : Page 26 := by decide +kernel
theorem page27 : Page 27 := by decide +kernel
theorem page28 : Page 28 := by decide +kernel
theorem page29 : Page 29 := by decide +kernel
theorem page30 : Page 30 := by decide +kernel
theorem page31 : Page 31 := by decide +kernel

#print axioms page24
#print axioms page25
#print axioms page26
#print axioms page27
#print axioms page28
#print axioms page29
#print axioms page30
#print axioms page31
end W51.ThreeWitness.Bank3
