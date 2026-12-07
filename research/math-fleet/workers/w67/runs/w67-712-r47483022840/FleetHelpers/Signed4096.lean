prelude
import FleetHelpers.SignedOrder18

namespace FleetHelpers.SignedOrder18
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- Exact integer endpoints obtained by the same triple-deletion recurrence. -/
theorem order1024 : bound 1006 = 98598789 := by decide +kernel
theorem order4096 : bound 4078 = 6324201745 := by decide +kernel
theorem ratio4096 : 2288971776*6324201745 = 1264840349*(4096*4095*4094/6) := by decide +kernel

#print axioms order4096
#print axioms ratio4096
end FleetHelpers.SignedOrder18
