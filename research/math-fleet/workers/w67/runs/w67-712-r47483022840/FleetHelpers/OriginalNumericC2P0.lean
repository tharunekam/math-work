import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c2r0 : Coherent 7 1876655827 839414 27350347158519187 [0,1,2,3,4,5,6,7] := by decide +kernel
theorem c2r1 : Coherent 7 1876655827 1396206 27350347158519187 [0,1,2,3,5,4,6,7] := by decide +kernel
theorem c2r2 : Coherent 7 1876655827 1815769 57735883567118771 [0,1,2,3,4,5,6,7] := by decide +kernel
theorem c2r3 : Coherent 7 1876655827 1946854 66767238002621347 [4,5,1,0,2,3,7,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
