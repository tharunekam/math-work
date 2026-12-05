import W51ThreeWitness

/-! Representative pages at the beginning, midpoint and end of the
complete singleton witness table. -/

namespace W51.ThreeWitness.Calibration

open W51.ThreeWitness

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem first : Page 0 := by decide +kernel
theorem middle : Page 32 := by decide +kernel
theorem last : Page 63 := by decide +kernel

#print axioms first
#print axioms middle
#print axioms last
end W51.ThreeWitness.Calibration
