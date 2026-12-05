import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c3r4 : Coherent 7 1878752963 1952998 27350347158519187 [3,6,2,0,4,7,1,5] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
