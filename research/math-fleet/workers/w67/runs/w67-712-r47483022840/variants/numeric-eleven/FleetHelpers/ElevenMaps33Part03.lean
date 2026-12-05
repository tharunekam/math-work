import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row24 : RegisteredMap (stage .c33) ⟨46958858311,1137714896472488201550907692859780707,[9,5,8,2,3,7,0,4,1,6]⟩ := by
  have hp : [9,5,8,2,3,7,0,4,1,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 46958858311 1137714896472488201550907692859780707 [9,5,8,2,3,7,0,4,1,6]
  decide +kernel

theorem row25 : RegisteredMap (stage .c33) ⟨66790742966,620640402966432866142467703215994579,[3,6,0,9,8,4,7,2,5,1]⟩ := by
  have hp : [3,6,0,9,8,4,7,2,5,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66790742966 620640402966432866142467703215994579 [3,6,0,9,8,4,7,2,5,1]
  decide +kernel

theorem row26 : RegisteredMap (stage .c33) ⟨66792774582,620640402966432866142467703215994579,[3,6,9,0,8,4,7,2,5,1]⟩ := by
  have hp : [3,6,9,0,8,4,7,2,5,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66792774582 620640402966432866142467703215994579 [3,6,9,0,8,4,7,2,5,1]
  decide +kernel

theorem row27 : RegisteredMap (stage .c33) ⟨66792807350,379684804002593477574767512307625507,[2,3,5,6,9,0,1,4,7,8]⟩ := by
  have hp : [2,3,5,6,9,0,1,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66792807350 379684804002593477574767512307625507 [2,3,5,6,9,0,1,4,7,8]
  decide +kernel

theorem row28 : RegisteredMap (stage .c33) ⟨66855591097,1228997940824597024175251013303528995,[2,3,4,5,8,0,1,9,7,6]⟩ := by
  have hp : [2,3,4,5,8,0,1,9,7,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66855591097 1228997940824597024175251013303528995 [2,3,4,5,8,0,1,9,7,6]
  decide +kernel

theorem row29 : RegisteredMap (stage .c33) ⟨66855689403,1137714896472488201550907692859780707,[0,7,5,9,4,8,2,1,3,6]⟩ := by
  have hp : [0,7,5,9,4,8,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66855689403 1137714896472488201550907692859780707 [0,7,5,9,4,8,2,1,3,6]
  decide +kernel

theorem row30 : RegisteredMap (stage .c33) ⟨66855689657,1137714896472488201550907692859780707,[7,0,5,9,4,8,2,1,3,6]⟩ := by
  have hp : [7,0,5,9,4,8,2,1,3,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66855689657 1137714896472488201550907692859780707 [7,0,5,9,4,8,2,1,3,6]
  decide +kernel

theorem row31 : RegisteredMap (stage .c33) ⟨66855689658,855104802653499003692692999949233827,[5,6,0,1,9,2,3,8,4,7]⟩ := by
  have hp : [5,6,0,1,9,2,3,8,4,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 66855689658 855104802653499003692692999949233827 [5,6,0,1,9,2,3,8,4,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
