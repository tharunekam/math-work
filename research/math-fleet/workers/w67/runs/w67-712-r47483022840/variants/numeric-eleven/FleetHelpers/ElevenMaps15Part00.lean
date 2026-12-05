import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check15
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c15) ⟨23048644558,379684804002593477574767512307625507,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 1189537791515338826774307 23048644558 379684804002593477574767512307625507 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check15
