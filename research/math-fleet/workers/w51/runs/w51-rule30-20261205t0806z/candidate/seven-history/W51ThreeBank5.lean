import W51ThreeWitness

/-! Kernel certificates for singleton witness pages 40 through 47. -/

namespace W51.ThreeWitness.Bank5
open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem page40 : Page 40 := by decide +kernel
theorem page41 : Page 41 := by decide +kernel
theorem page42 : Page 42 := by decide +kernel
theorem page43 : Page 43 := by decide +kernel
theorem page44 : Page 44 := by decide +kernel
theorem page45 : Page 45 := by decide +kernel
theorem page46 : Page 46 := by decide +kernel
theorem page47 : Page 47 := by decide +kernel

#print axioms page40
#print axioms page41
#print axioms page42
#print axioms page43
#print axioms page44
#print axioms page45
#print axioms page46
#print axioms page47
end W51.ThreeWitness.Bank5
