import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t32 : Local 10 [0,6,9] := by decide +kernel
theorem t33 : Local 10 [0,7,8] := by decide +kernel
theorem t34 : Local 10 [0,7,9] := by decide +kernel
theorem t35 : Local 10 [0,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
