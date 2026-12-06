import W51SharpPrefix

/-! Four complete high-delay families of increasing prefix-cover size.
They contain 4, 32, 287 and 1,045 terminal prefixes respectively. -/

namespace W51.SharpPrefixCalibration
open W51.SharpPrefix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pattern8 : family 8=true := by decide +kernel
theorem pattern107 : family 107=true := by decide +kernel
theorem pattern120 : family 120=true := by decide +kernel
theorem pattern56 : family 56=true := by decide +kernel

#print axioms pattern8
#print axioms pattern107
#print axioms pattern120
#print axioms pattern56
end W51.SharpPrefixCalibration
