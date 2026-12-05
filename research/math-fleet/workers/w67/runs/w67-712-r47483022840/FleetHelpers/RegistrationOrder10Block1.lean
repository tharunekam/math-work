import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t8 : Local 10 [0,2,3] := by decide +kernel
theorem t9 : Local 10 [0,2,4] := by decide +kernel
theorem t10 : Local 10 [0,2,5] := by decide +kernel
theorem t11 : Local 10 [0,2,6] := by decide +kernel
theorem t12 : Local 10 [0,2,7] := by decide +kernel
theorem t13 : Local 10 [0,2,8] := by decide +kernel
theorem t14 : Local 10 [0,2,9] := by decide +kernel
theorem t15 : Local 10 [0,3,4] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
