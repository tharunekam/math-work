import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c33) ⟨18753677262,620640402966432866142467703215994579,[4,7,3,6,2,9,0,5,8,1]⟩ := by
  have hp : [4,7,3,6,2,9,0,5,8,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 18753677262 620640402966432866142467703215994579 [4,7,3,6,2,9,0,5,8,1]
  decide +kernel

theorem row9 : RegisteredMap (stage .c33) ⟨19178108782,1137714896472488201550907692859780707,[8,2,0,7,1,5,9,3,4,6]⟩ := by
  have hp : [8,2,0,7,1,5,9,3,4,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 19178108782 1137714896472488201550907692859780707 [8,2,0,7,1,5,9,3,4,6]
  decide +kernel

theorem row10 : RegisteredMap (stage .c33) ⟨19182172014,1137714896472488201550907692859780707,[8,2,7,0,1,5,9,3,4,6]⟩ := by
  have hp : [8,2,7,0,1,5,9,3,4,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 19182172014 1137714896472488201550907692859780707 [8,2,7,0,1,5,9,3,4,6]
  decide +kernel

theorem row11 : RegisteredMap (stage .c33) ⟨19182270318,855104802653499003692692999949233827,[2,3,5,6,8,0,1,4,9,7]⟩ := by
  have hp : [2,3,5,6,8,0,1,4,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 19182270318 855104802653499003692692999949233827 [2,3,5,6,8,0,1,4,9,7]
  decide +kernel

theorem row12 : RegisteredMap (stage .c33) ⟨21974902734,379684804002593477574767512307625507,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 21974902734 379684804002593477574767512307625507 [0,1,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row13 : RegisteredMap (stage .c33) ⟨22332096382,1228997940824597024175251013303528995,[0,1,2,3,9,4,5,7,8,6]⟩ := by
  have hp : [0,1,2,3,9,4,5,7,8,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 22332096382 1228997940824597024175251013303528995 [0,1,2,3,9,4,5,7,8,6]
  decide +kernel

theorem row14 : RegisteredMap (stage .c33) ⟨33069506366,1192084322406373494543728335819353763,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  have hp : [4,5,0,1,9,2,3,8,6,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 33069506366 1192084322406373494543728335819353763 [4,5,0,1,9,2,3,8,6,7]
  decide +kernel

theorem row15 : RegisteredMap (stage .c33) ⟨45415357625,1192084322406373494543728335819353763,[0,1,2,3,6,4,5,9,8,7]⟩ := by
  have hp : [0,1,2,3,6,4,5,9,8,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 45415357625 1192084322406373494543728335819353763 [0,1,2,3,6,4,5,9,8,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
