import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t36 : Local 10 [1,2,3] := by decide +kernel
theorem t37 : Local 10 [1,2,4] := by decide +kernel
theorem t38 : Local 10 [1,2,5] := by decide +kernel
theorem t39 : Local 10 [1,2,6] := by decide +kernel
theorem t40 : Local 10 [1,2,7] := by decide +kernel
theorem t41 : Local 10 [1,2,8] := by decide +kernel
theorem t42 : Local 10 [1,2,9] := by decide +kernel
theorem t43 : Local 10 [1,3,4] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
