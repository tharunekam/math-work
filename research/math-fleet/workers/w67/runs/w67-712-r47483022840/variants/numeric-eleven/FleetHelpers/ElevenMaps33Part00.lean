import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c33) ⟨805263601,620640402966432866142467703215994579,[0,9,4,7,5,3,6,8,2,1]⟩ := by
  have hp : [0,9,4,7,5,3,6,8,2,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 805263601 620640402966432866142467703215994579 [0,9,4,7,5,3,6,8,2,1]
  decide +kernel

theorem row1 : RegisteredMap (stage .c33) ⟨805271729,620640402966432866142467703215994579,[9,0,4,7,5,3,6,8,2,1]⟩ := by
  have hp : [9,0,4,7,5,3,6,8,2,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 805271729 620640402966432866142467703215994579 [9,0,4,7,5,3,6,8,2,1]
  decide +kernel

theorem row2 : RegisteredMap (stage .c33) ⟨805271792,379684804002593477574767512307625507,[5,6,0,1,7,2,3,9,4,8]⟩ := by
  have hp : [5,6,0,1,7,2,3,9,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 805271792 379684804002593477574767512307625507 [5,6,0,1,7,2,3,9,4,8]
  decide +kernel

theorem row3 : RegisteredMap (stage .c33) ⟨2145265486,947339015746503470837558567911550627,[2,9,0,7,1,8,4,3,5,6]⟩ := by
  have hp : [2,9,0,7,1,8,4,3,5,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 2145265486 947339015746503470837558567911550627 [2,9,0,7,1,8,4,3,5,6]
  decide +kernel

theorem row4 : RegisteredMap (stage .c33) ⟨5868775374,620640402966432866142467703215994579,[4,7,3,6,2,0,9,5,8,1]⟩ := by
  have hp : [4,7,3,6,2,0,9,5,8,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 5868775374 620640402966432866142467703215994579 [4,7,3,6,2,0,9,5,8,1]
  decide +kernel

theorem row5 : RegisteredMap (stage .c33) ⟨6360444766,1137714896472488201550907692859780707,[8,2,0,7,1,9,5,3,4,6]⟩ := by
  have hp : [8,2,0,7,1,9,5,3,4,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 6360444766 1137714896472488201550907692859780707 [8,2,0,7,1,9,5,3,4,6]
  decide +kernel

theorem row6 : RegisteredMap (stage .c33) ⟨6368571230,1137714896472488201550907692859780707,[8,2,7,0,1,9,5,3,4,6]⟩ := by
  have hp : [8,2,7,0,1,9,5,3,4,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 6368571230 1137714896472488201550907692859780707 [8,2,7,0,1,9,5,3,4,6]
  decide +kernel

theorem row7 : RegisteredMap (stage .c33) ⟨6368800606,855104802653499003692692999949233827,[2,3,5,6,8,1,0,4,9,7]⟩ := by
  have hp : [2,3,5,6,8,1,0,4,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3607389430744597176186659 6368800606 855104802653499003692692999949233827 [2,3,5,6,8,1,0,4,9,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
