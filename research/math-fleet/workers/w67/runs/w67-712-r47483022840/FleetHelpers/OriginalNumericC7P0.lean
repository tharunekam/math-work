import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c7r0 : Coherent 8 30738491954281379 66819022 3607389430744597176186659 [0,1,2,3,4,5,6,7,8] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
