import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t16 : Local 10 [0,3,5] := by decide +kernel
theorem t17 : Local 10 [0,3,6] := by decide +kernel
theorem t18 : Local 10 [0,3,7] := by decide +kernel
theorem t19 : Local 10 [0,3,8] := by decide +kernel
theorem t20 : Local 10 [0,3,9] := by decide +kernel
theorem t21 : Local 10 [0,4,5] := by decide +kernel
theorem t22 : Local 10 [0,4,6] := by decide +kernel
theorem t23 : Local 10 [0,4,7] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
