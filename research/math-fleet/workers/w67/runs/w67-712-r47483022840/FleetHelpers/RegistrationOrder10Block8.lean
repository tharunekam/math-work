import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t60 : Local 10 [1,6,9] := by decide +kernel
theorem t61 : Local 10 [1,7,8] := by decide +kernel
theorem t62 : Local 10 [1,7,9] := by decide +kernel
theorem t63 : Local 10 [1,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
