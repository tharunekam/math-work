import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r8 : Coherent 6 261091 15751 1878752963 [2,3,4,5,0,1,6] := by decide +kernel
theorem c0r9 : Coherent 6 261091 15769 268402627 [2,3,4,5,0,1,6] := by decide +kernel
theorem c0r10 : Coherent 6 261091 18294 1876655827 [4,5,0,1,3,2,6] := by decide +kernel
theorem c0r11 : Coherent 6 261091 19182 1876655827 [4,5,0,1,2,3,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
