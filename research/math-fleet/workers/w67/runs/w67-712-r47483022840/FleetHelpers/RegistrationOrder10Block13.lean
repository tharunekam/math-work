import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t93 : Local 10 [3,5,9] := by decide +kernel
theorem t94 : Local 10 [3,6,7] := by decide +kernel
theorem t95 : Local 10 [3,6,8] := by decide +kernel
theorem t96 : Local 10 [3,6,9] := by decide +kernel
theorem t97 : Local 10 [3,7,8] := by decide +kernel
theorem t98 : Local 10 [3,7,9] := by decide +kernel
theorem t99 : Local 10 [3,8,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
