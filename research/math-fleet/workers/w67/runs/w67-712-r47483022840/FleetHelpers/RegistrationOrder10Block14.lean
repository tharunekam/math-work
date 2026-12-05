import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t100 : Local 10 [4,5,6] := by decide +kernel
theorem t101 : Local 10 [4,5,7] := by decide +kernel
theorem t102 : Local 10 [4,5,8] := by decide +kernel
theorem t103 : Local 10 [4,5,9] := by decide +kernel
theorem t104 : Local 10 [4,6,7] := by decide +kernel
theorem t105 : Local 10 [4,6,8] := by decide +kernel
theorem t106 : Local 10 [4,6,9] := by decide +kernel
theorem t107 : Local 10 [4,7,8] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
