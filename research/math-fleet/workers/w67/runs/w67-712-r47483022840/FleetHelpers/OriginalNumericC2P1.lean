import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c2r4 : Coherent 7 1876655827 1952998 57735883567118771 [0,7,1,4,3,6,5,2] := by decide +kernel
theorem c2r5 : Coherent 7 1876655827 2077894 30738440985099171 [5,4,1,0,2,3,7,6] := by decide +kernel
theorem c2r6 : Coherent 7 1876655827 2077897 27350347158519187 [3,2,5,4,0,1,7,6] := by decide +kernel
theorem c2r7 : Coherent 7 1876655827 2077905 27350347158519187 [3,2,5,4,1,0,7,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
