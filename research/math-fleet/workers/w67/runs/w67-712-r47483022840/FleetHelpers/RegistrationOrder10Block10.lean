import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t72 : Local 10 [2,4,7] := by decide +kernel
theorem t73 : Local 10 [2,4,8] := by decide +kernel
theorem t74 : Local 10 [2,4,9] := by decide +kernel
theorem t75 : Local 10 [2,5,6] := by decide +kernel
theorem t76 : Local 10 [2,5,7] := by decide +kernel
theorem t77 : Local 10 [2,5,8] := by decide +kernel
theorem t78 : Local 10 [2,5,9] := by decide +kernel
theorem t79 : Local 10 [2,6,7] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
