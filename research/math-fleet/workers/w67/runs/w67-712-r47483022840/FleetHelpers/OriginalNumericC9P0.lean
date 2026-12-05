import FleetHelpers.NumericRegistration

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem c9r0 : Coherent 8 27350347158519187 251578825 3607389430744597176186659 [2,4,7,0,5,8,1,6,3] := by decide +kernel

end FleetHelpers.OriginalNumericMaps
