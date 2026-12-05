import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check30
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c30) ⟨29259142089,620640402966432866142467703215994579,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17502505297404142623390547 29259142089 620640402966432866142467703215994579 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row1 : RegisteredMap (stage .c30) ⟨29259158345,379684804002593477574767512307625507,[5,9,4,2,0,7,3,1,8,6]⟩ := by
  have hp : [5,9,4,2,0,7,3,1,8,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17502505297404142623390547 29259158345 379684804002593477574767512307625507 [5,9,4,2,0,7,3,1,8,6]
  decide +kernel

theorem row2 : RegisteredMap (stage .c30) ⟨29259158472,379684804002593477574767512307625507,[5,8,4,2,0,7,3,1,9,6]⟩ := by
  have hp : [5,8,4,2,0,7,3,1,9,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17502505297404142623390547 29259158472 379684804002593477574767512307625507 [5,8,4,2,0,7,3,1,9,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check30
