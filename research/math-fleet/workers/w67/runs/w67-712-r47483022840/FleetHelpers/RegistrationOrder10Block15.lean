import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t108 : Local 10 [4,7,9] := by decide +kernel
theorem t109 : Local 10 [4,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
