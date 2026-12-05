import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check20
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c20) ⟨66889145529,1192084322406373494543728335819353763,[0,1,2,7,6,4,5,9,8,3]⟩ := by
  have hp : [0,1,2,7,6,4,5,9,8,3].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3601486481648209374410531 66889145529 1192084322406373494543728335819353763 [0,1,2,7,6,4,5,9,8,3]
  decide +kernel

theorem row1 : RegisteredMap (stage .c20) ⟨66889243835,1228533753233421830776333199022485155,[0,7,5,8,4,9,2,1,3,6]⟩ := by
  have hp : [0,7,5,8,4,9,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3601486481648209374410531 66889243835 1228533753233421830776333199022485155 [0,7,5,8,4,9,2,1,3,6]
  decide +kernel

theorem row2 : RegisteredMap (stage .c20) ⟨66889244089,1228533753233421830776333199022485155,[7,0,5,8,4,9,2,1,3,6]⟩ := by
  have hp : [7,0,5,8,4,9,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3601486481648209374410531 66889244089 1228533753233421830776333199022485155 [7,0,5,8,4,9,2,1,3,6]
  decide +kernel

theorem row3 : RegisteredMap (stage .c20) ⟨66889244090,1192563489072005443947296628425862819,[8,5,2,4,7,0,9,6,1,3]⟩ := by
  have hp : [8,5,2,4,7,0,9,6,1,3].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3601486481648209374410531 66889244090 1192563489072005443947296628425862819 [8,5,2,4,7,0,9,6,1,3]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check20
