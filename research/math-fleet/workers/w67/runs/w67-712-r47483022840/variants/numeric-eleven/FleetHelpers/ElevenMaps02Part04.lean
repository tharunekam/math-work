import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row32 : RegisteredMap (stage .c2) ⟨249181134,17500582399887237343803171,[5,6,8,0,7,2,3,1,4]⟩ := by
  have hp : [5,6,8,0,7,2,3,1,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 249181134 17500582399887237343803171 [5,6,8,0,7,2,3,1,4]
  decide +kernel

theorem row33 : RegisteredMap (stage .c2) ⟨249418182,2814179579688075508250403,[4,5,0,1,7,2,3,8,6]⟩ := by
  have hp : [4,5,0,1,7,2,3,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 249418182 2814179579688075508250403 [4,5,0,1,7,2,3,8,6]
  decide +kernel

theorem row34 : RegisteredMap (stage .c2) ⟨249672654,17500582399887237343803171,[5,6,0,8,7,2,3,1,4]⟩ := by
  have hp : [5,6,0,8,7,2,3,1,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 249672654 17500582399887237343803171 [5,6,0,8,7,2,3,1,4]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
