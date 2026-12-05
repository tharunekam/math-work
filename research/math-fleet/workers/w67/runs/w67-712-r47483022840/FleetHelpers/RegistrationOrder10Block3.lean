import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t24 : Local 10 [0,4,8] := by decide +kernel
theorem t25 : Local 10 [0,4,9] := by decide +kernel
theorem t26 : Local 10 [0,5,6] := by decide +kernel
theorem t27 : Local 10 [0,5,7] := by decide +kernel
theorem t28 : Local 10 [0,5,8] := by decide +kernel
theorem t29 : Local 10 [0,5,9] := by decide +kernel
theorem t30 : Local 10 [0,6,7] := by decide +kernel
theorem t31 : Local 10 [0,6,8] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
