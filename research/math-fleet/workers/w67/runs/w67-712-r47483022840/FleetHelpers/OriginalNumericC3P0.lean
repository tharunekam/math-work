import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c3r0 : Coherent 7 1878752963 259897 30738491954281379 [0,1,7,2,5,6,4,3] := by decide +kernel
theorem c3r1 : Coherent 7 1878752963 839414 57735883567118771 [4,5,1,0,3,2,7,6] := by decide +kernel
theorem c3r2 : Coherent 7 1878752963 1396206 57735883567118771 [4,5,1,0,2,3,7,6] := by decide +kernel
theorem c3r3 : Coherent 7 1878752963 1946854 30738440985099171 [5,6,1,0,2,3,7,4] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
