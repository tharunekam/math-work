import FleetHelpers.RegistrationBasis

namespace FleetHelpers.RegistrationBasis.Order10
open FleetHelpers.LinkGeometry FleetHelpers.RegisteredLinks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem t0 : Local 10 [0,1,2] := by decide +kernel
theorem t1 : Local 10 [0,1,3] := by decide +kernel
theorem t2 : Local 10 [0,1,4] := by decide +kernel
theorem t3 : Local 10 [0,1,5] := by decide +kernel
theorem t4 : Local 10 [0,1,6] := by decide +kernel
theorem t5 : Local 10 [0,1,7] := by decide +kernel
theorem t6 : Local 10 [0,1,8] := by decide +kernel
theorem t7 : Local 10 [0,1,9] := by decide +kernel

end FleetHelpers.RegistrationBasis.Order10
