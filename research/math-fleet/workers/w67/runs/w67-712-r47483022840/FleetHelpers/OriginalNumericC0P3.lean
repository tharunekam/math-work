import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r12 : Coherent 6 261091 21366 1876655827 [4,5,1,0,3,2,6] := by decide +kernel
theorem c0r13 : Coherent 6 261091 21878 1878752963 [4,5,0,1,3,2,6] := by decide +kernel
theorem c0r14 : Coherent 6 261091 23221 22798098131 [0,1,2,3,4,5,6] := by decide +kernel
theorem c0r15 : Coherent 6 261091 23371 22798098131 [0,1,3,2,5,4,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
