import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row32 : RegisteredMap (stage .c33) ⟨66857721021,1137714896472488201550907692859780707,[0,7,9,5,4,8,2,1,3,6]⟩ := by
  have hp : [0,7,9,5,4,8,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66857721021 1137714896472488201550907692859780707 [0,7,9,5,4,8,2,1,3,6]
  decide +kernel

theorem row33 : RegisteredMap (stage .c33) ⟨66857721529,1137714896472488201550907692859780707,[7,0,9,5,4,8,2,1,3,6]⟩ := by
  have hp : [7,0,9,5,4,8,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66857721529 1137714896472488201550907692859780707 [7,0,9,5,4,8,2,1,3,6]
  decide +kernel

theorem row34 : RegisteredMap (stage .c33) ⟨66857721532,855104802653499003692692999949233827,[5,6,1,0,9,2,3,8,4,7]⟩ := by
  have hp : [5,6,1,0,9,2,3,8,4,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66857721532 855104802653499003692692999949233827 [5,6,1,0,9,2,3,8,4,7]
  decide +kernel

theorem row35 : RegisteredMap (stage .c33) ⟨66857787326,947339015746503470837558567911550627,[0,7,4,8,5,9,2,1,3,6]⟩ := by
  have hp : [0,7,4,8,5,9,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66857787326 947339015746503470837558567911550627 [0,7,4,8,5,9,2,1,3,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
