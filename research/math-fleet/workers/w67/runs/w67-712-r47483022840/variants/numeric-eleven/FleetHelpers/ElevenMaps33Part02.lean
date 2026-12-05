import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row16 : RegisteredMap (stage .c33) ⟨45885105073,855104802653499003692692999949233827,[0,1,2,3,4,5,6,9,8,7]⟩ := by
  have hp : [0,1,2,3,4,5,6,9,8,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 45885105073 855104802653499003692692999949233827 [0,1,2,3,4,5,6,9,8,7]
  decide +kernel

theorem row17 : RegisteredMap (stage .c33) ⟨45885118535,855104802653499003692692999949233827,[1,0,2,3,4,5,6,9,8,7]⟩ := by
  have hp : [1,0,2,3,4,5,6,9,8,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 45885118535 855104802653499003692692999949233827 [1,0,2,3,4,5,6,9,8,7]
  decide +kernel

theorem row18 : RegisteredMap (stage .c33) ⟨45885118641,947339015746503470837558567911550627,[4,8,2,9,3,0,7,5,1,6]⟩ := by
  have hp : [4,8,2,9,3,0,7,5,1,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 45885118641 947339015746503470837558567911550627 [4,8,2,9,3,0,7,5,1,6]
  decide +kernel

theorem row19 : RegisteredMap (stage .c33) ⟨46956685134,1192084322406373494543728335819353763,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  have hp : [2,3,4,5,8,0,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46956685134 1192084322406373494543728335819353763 [2,3,4,5,8,0,1,6,9,7]
  decide +kernel

theorem row20 : RegisteredMap (stage .c33) ⟨46958846790,1228997940824597024175251013303528995,[4,5,0,1,7,2,3,8,9,6]⟩ := by
  have hp : [4,5,0,1,7,2,3,8,9,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46958846790 1228997940824597024175251013303528995 [4,5,0,1,7,2,3,8,9,6]
  decide +kernel

theorem row21 : RegisteredMap (stage .c33) ⟨46958846865,1137714896472488201550907692859780707,[5,9,8,2,3,0,7,4,1,6]⟩ := by
  have hp : [5,9,8,2,3,0,7,4,1,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46958846865 1137714896472488201550907692859780707 [5,9,8,2,3,0,7,4,1,6]
  decide +kernel

theorem row22 : RegisteredMap (stage .c33) ⟨46958846881,1137714896472488201550907692859780707,[5,9,8,2,3,7,0,4,1,6]⟩ := by
  have hp : [5,9,8,2,3,7,0,4,1,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46958846881 1137714896472488201550907692859780707 [5,9,8,2,3,7,0,4,1,6]
  decide +kernel

theorem row23 : RegisteredMap (stage .c33) ⟨46958856263,1137714896472488201550907692859780707,[9,5,8,2,3,0,7,4,1,6]⟩ := by
  have hp : [9,5,8,2,3,0,7,4,1,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46958856263 1137714896472488201550907692859780707 [9,5,8,2,3,0,7,4,1,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
