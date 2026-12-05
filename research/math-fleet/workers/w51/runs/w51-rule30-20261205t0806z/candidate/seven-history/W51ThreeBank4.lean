import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 32 through 39. -/

namespace W51.ThreeWitness.Bank4
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page33 : Page 33 := by decide +kernel
theorem page34 : Page 34 := by decide +kernel
theorem page35 : Page 35 := by decide +kernel
theorem page36 : Page 36 := by decide +kernel
theorem page37 : Page 37 := by decide +kernel
theorem page38 : Page 38 := by decide +kernel
theorem page39 : Page 39 := by decide +kernel

#print axioms page33
#print axioms page34
#print axioms page35
#print axioms page36
#print axioms page37
#print axioms page38
#print axioms page39
end W51.ThreeWitness.Bank4
