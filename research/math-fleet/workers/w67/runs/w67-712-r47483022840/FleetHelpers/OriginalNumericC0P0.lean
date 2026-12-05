import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r0 : Coherent 6 261091 1022 268402627 [0,1,2,3,4,5,6] := by decide +kernel
theorem c0r1 : Coherent 6 261091 3997 1876655827 [0,1,2,3,4,5,6] := by decide +kernel
theorem c0r2 : Coherent 6 261091 4057 1876655827 [1,0,2,3,4,5,6] := by decide +kernel
theorem c0r3 : Coherent 6 261091 4060 1878752963 [0,1,2,3,4,5,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
