import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t52 : Local 10 [1,4,8] := by decide +kernel
theorem t53 : Local 10 [1,4,9] := by decide +kernel
theorem t54 : Local 10 [1,5,6] := by decide +kernel
theorem t55 : Local 10 [1,5,7] := by decide +kernel
theorem t56 : Local 10 [1,5,8] := by decide +kernel
theorem t57 : Local 10 [1,5,9] := by decide +kernel
theorem t58 : Local 10 [1,6,7] := by decide +kernel
theorem t59 : Local 10 [1,6,8] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
