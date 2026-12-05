import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check10
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c10) ⟨33770922950,950814800120264502385234662842429027,[0,9,2,3,4,5,6,7,8,1]⟩ := by
  have hp : [0,9,2,3,4,5,6,7,8,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729303905697462051 33770922950 950814800120264502385234662842429027 [0,9,2,3,4,5,6,7,8,1]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check10
