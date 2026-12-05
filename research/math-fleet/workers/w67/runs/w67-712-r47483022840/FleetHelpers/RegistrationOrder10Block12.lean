import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t85 : Local 10 [3,4,5] := by decide +kernel
theorem t86 : Local 10 [3,4,6] := by decide +kernel
theorem t87 : Local 10 [3,4,7] := by decide +kernel
theorem t88 : Local 10 [3,4,8] := by decide +kernel
theorem t89 : Local 10 [3,4,9] := by decide +kernel
theorem t90 : Local 10 [3,5,6] := by decide +kernel
theorem t91 : Local 10 [3,5,7] := by decide +kernel
theorem t92 : Local 10 [3,5,8] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
