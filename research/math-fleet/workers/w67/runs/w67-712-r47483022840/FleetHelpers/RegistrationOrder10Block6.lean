import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t44 : Local 10 [1,3,5] := by decide +kernel
theorem t45 : Local 10 [1,3,6] := by decide +kernel
theorem t46 : Local 10 [1,3,7] := by decide +kernel
theorem t47 : Local 10 [1,3,8] := by decide +kernel
theorem t48 : Local 10 [1,3,9] := by decide +kernel
theorem t49 : Local 10 [1,4,5] := by decide +kernel
theorem t50 : Local 10 [1,4,6] := by decide +kernel
theorem t51 : Local 10 [1,4,7] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
