import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 0 through 7. -/

namespace W51.ThreeWitness.Bank0
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page1 : Page 1 := by decide +kernel
theorem page2 : Page 2 := by decide +kernel
theorem page3 : Page 3 := by decide +kernel
theorem page4 : Page 4 := by decide +kernel
theorem page5 : Page 5 := by decide +kernel
theorem page6 : Page 6 := by decide +kernel
theorem page7 : Page 7 := by decide +kernel

#print axioms page1
#print axioms page2
#print axioms page3
#print axioms page4
#print axioms page5
#print axioms page6
#print axioms page7
end W51.ThreeWitness.Bank0
