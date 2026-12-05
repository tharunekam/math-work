import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c1r4 : Coherent 7 268402627 1569001 30738440985099171 [0,1,2,3,5,4,6,7] := by decide +kernel
theorem c1r5 : Coherent 7 268402627 1570055 30738440985099171 [1,0,2,3,5,4,6,7] := by decide +kernel
theorem c1r6 : Coherent 7 268402627 1570089 30738491954281379 [0,1,2,3,5,4,6,7] := by decide +kernel
theorem c1r7 : Coherent 7 268402627 1831129 30738440985099171 [0,1,2,3,5,6,4,7] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
