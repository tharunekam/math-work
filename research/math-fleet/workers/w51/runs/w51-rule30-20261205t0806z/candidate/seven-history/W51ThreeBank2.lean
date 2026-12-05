import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 16 through 23. -/

namespace W51.ThreeWitness.Bank2
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page16 : Page 16 := by decide +kernel
theorem page17 : Page 17 := by decide +kernel
theorem page18 : Page 18 := by decide +kernel
theorem page19 : Page 19 := by decide +kernel
theorem page20 : Page 20 := by decide +kernel
theorem page21 : Page 21 := by decide +kernel
theorem page22 : Page 22 := by decide +kernel
theorem page23 : Page 23 := by decide +kernel

#print axioms page16
#print axioms page17
#print axioms page18
#print axioms page19
#print axioms page20
#print axioms page21
#print axioms page22
#print axioms page23
end W51.ThreeWitness.Bank2
