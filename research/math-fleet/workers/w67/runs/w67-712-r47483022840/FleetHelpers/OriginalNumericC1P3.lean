import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c1r12 : Coherent 7 268402627 2056654 30738491954281379 [5,6,0,1,7,2,3,4] := by decide +kernel
theorem c1r13 : Coherent 7 268402627 2093254 3716898485156771 [4,5,0,1,2,3,7,6] := by decide +kernel
theorem c1r14 : Coherent 7 268402627 2093257 66767238002621347 [0,1,2,3,4,5,6,7] := by decide +kernel
theorem c1r15 : Coherent 7 268402627 2093265 66767238002621347 [0,1,2,3,5,4,6,7] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
