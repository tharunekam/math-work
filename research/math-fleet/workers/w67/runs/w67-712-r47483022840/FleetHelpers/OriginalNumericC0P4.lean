import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r16 : Coherent 6 261091 25326 1876655827 [4,5,1,0,2,3,6] := by decide +kernel
theorem c0r17 : Coherent 6 261091 26323 22798098131 [0,1,3,2,4,5,6] := by decide +kernel
theorem c0r18 : Coherent 6 261091 26413 22798098131 [0,1,2,3,5,4,6] := by decide +kernel
theorem c0r19 : Coherent 6 261091 26862 1878752963 [4,5,0,1,2,3,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
