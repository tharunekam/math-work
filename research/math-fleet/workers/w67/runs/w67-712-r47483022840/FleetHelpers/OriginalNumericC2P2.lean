import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c2r8 : Coherent 7 1876655827 2077922 30738440985099171 [5,4,1,7,2,3,0,6] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
