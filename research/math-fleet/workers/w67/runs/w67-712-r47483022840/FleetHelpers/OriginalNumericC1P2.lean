import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c1r8 : Coherent 7 268402627 1831687 30738440985099171 [1,0,2,3,5,6,4,7] := by decide +kernel
theorem c1r9 : Coherent 7 268402627 1831705 30738491954281379 [0,1,2,3,5,6,4,7] := by decide +kernel
theorem c1r10 : Coherent 7 268402627 1946854 30738491954281379 [5,6,0,1,2,3,7,4] := by decide +kernel
theorem c1r11 : Coherent 7 268402627 2020054 30738491954281379 [5,6,0,1,2,7,3,4] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
