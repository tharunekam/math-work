import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c1r16 : Coherent 7 268402627 2093281 66767238002621347 [0,1,2,3,5,6,4,7] := by decide +kernel
theorem c1r17 : Coherent 7 268402627 2093319 66767238002621347 [1,0,2,3,4,5,6,7] := by decide +kernel
theorem c1r18 : Coherent 7 268402627 2093575 66767238002621347 [1,0,2,3,5,4,6,7] := by decide +kernel
theorem c1r19 : Coherent 7 268402627 2094087 66767238002621347 [1,0,2,3,5,6,4,7] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
