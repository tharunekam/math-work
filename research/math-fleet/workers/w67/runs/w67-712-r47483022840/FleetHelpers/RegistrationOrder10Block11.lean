import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t80 : Local 10 [2,6,8] := by decide +kernel
theorem t81 : Local 10 [2,6,9] := by decide +kernel
theorem t82 : Local 10 [2,7,8] := by decide +kernel
theorem t83 : Local 10 [2,7,9] := by decide +kernel
theorem t84 : Local 10 [2,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
