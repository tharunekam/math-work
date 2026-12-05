import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c1r0 : Coherent 7 268402627 259897 3716898485156771 [0,1,2,3,4,5,6,7] := by decide +kernel
theorem c1r1 : Coherent 7 268402627 1044721 30738440985099171 [0,1,2,3,4,5,6,7] := by decide +kernel
theorem c1r2 : Coherent 7 268402627 1046023 30738440985099171 [1,0,2,3,4,5,6,7] := by decide +kernel
theorem c1r3 : Coherent 7 268402627 1046065 30738491954281379 [0,1,2,3,4,5,6,7] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
