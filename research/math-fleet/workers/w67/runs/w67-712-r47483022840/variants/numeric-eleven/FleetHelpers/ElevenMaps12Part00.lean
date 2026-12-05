import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check12
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c12) ⟨45415365817,1192084322406373489779205803084590755,[0,1,2,3,6,4,5,9,8,7]⟩ := by
  have hp : [0,1,2,3,6,4,5,9,8,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430375303003174691 45415365817 1192084322406373489779205803084590755 [0,1,2,3,6,4,5,9,8,7]
  decide +kernel

theorem row1 : RegisteredMap (stage .c12) ⟨45885126833,855104802653499003692692999949233827,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430375303003174691 45885126833 855104802653499003692692999949233827 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row2 : RegisteredMap (stage .c12) ⟨66855599289,1228997713662599815307689094336474659,[2,3,4,5,8,0,1,9,7,6]⟩ := by
  have hp : [2,3,4,5,8,0,1,9,7,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430375303003174691 66855599289 1228997713662599815307689094336474659 [2,3,4,5,8,0,1,9,7,6]
  decide +kernel

theorem row3 : RegisteredMap (stage .c12) ⟨66855697595,1228533753233421830776333199022485155,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430375303003174691 66855697595 1228533753233421830776333199022485155 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row4 : RegisteredMap (stage .c12) ⟨66857729213,1228533753233421830776333199022485155,[0,1,3,9,4,5,6,7,8,2]⟩ := by
  have hp : [0,1,3,9,4,5,6,7,8,2].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430375303003174691 66857729213 1228533753233421830776333199022485155 [0,1,3,9,4,5,6,7,8,2]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check12
