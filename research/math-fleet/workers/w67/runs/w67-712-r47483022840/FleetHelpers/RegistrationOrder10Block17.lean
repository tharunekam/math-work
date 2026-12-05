import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t116 : Local 10 [6,7,8] := by decide +kernel
theorem t117 : Local 10 [6,7,9] := by decide +kernel
theorem t118 : Local 10 [6,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
