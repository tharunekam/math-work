import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c0r24 : Coherent 6 261091 32007 1876655827 [2,3,4,5,1,0,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
