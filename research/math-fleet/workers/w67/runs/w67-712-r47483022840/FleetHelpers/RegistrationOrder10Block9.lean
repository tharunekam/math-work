import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t64 : Local 10 [2,3,4] := by decide +kernel
theorem t65 : Local 10 [2,3,5] := by decide +kernel
theorem t66 : Local 10 [2,3,6] := by decide +kernel
theorem t67 : Local 10 [2,3,7] := by decide +kernel
theorem t68 : Local 10 [2,3,8] := by decide +kernel
theorem t69 : Local 10 [2,3,9] := by decide +kernel
theorem t70 : Local 10 [2,4,5] := by decide +kernel
theorem t71 : Local 10 [2,4,6] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
