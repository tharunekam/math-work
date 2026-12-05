import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c5r0 : Coherent 8 3716898485156771 266195398 17916298368533164046874403 [0,1,2,3,4,5,6,7,8] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
