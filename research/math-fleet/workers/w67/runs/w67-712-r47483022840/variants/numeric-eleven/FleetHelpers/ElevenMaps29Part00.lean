import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check29
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c29) ⟨29259142089,855104802653499003692692999949233827,[1,9,8,5,2,4,6,3,7,0]⟩ := by
  have hp : [1,9,8,5,2,4,6,3,7,0].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17502505297259290625436499 29259142089 855104802653499003692692999949233827 [1,9,8,5,2,4,6,3,7,0]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check29
