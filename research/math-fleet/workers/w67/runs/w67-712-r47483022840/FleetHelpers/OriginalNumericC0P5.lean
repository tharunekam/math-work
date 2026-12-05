import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r20 : Coherent 6 261091 31846 268402627 [4,5,0,1,2,3,6] := by decide +kernel
theorem c0r21 : Coherent 6 261091 31849 1876655827 [3,2,4,5,0,1,6] := by decide +kernel
theorem c0r22 : Coherent 6 261091 31857 1876655827 [3,2,4,5,1,0,6] := by decide +kernel
theorem c0r23 : Coherent 6 261091 31879 1876655827 [2,3,4,5,0,1,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
