import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r4 : Coherent 6 261091 13211 1876655827 [0,1,3,2,4,5,6] := by decide +kernel
theorem c0r5 : Coherent 6 261091 13241 1876655827 [1,0,3,2,4,5,6] := by decide +kernel
theorem c0r6 : Coherent 6 261091 13242 1878752963 [0,1,3,2,4,5,6] := by decide +kernel
theorem c0r7 : Coherent 6 261091 15481 1878752963 [3,2,4,5,0,1,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
