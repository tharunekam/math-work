import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t110 : Local 10 [5,6,7] := by decide +kernel
theorem t111 : Local 10 [5,6,8] := by decide +kernel
theorem t112 : Local 10 [5,6,9] := by decide +kernel
theorem t113 : Local 10 [5,7,8] := by decide +kernel
theorem t114 : Local 10 [5,7,9] := by decide +kernel
theorem t115 : Local 10 [5,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
