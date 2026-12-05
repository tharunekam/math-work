import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c2) ⟨58430414,3305157975840939882510115,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 58430414 3305157975840939882510115 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row9 : RegisteredMap (stage .c2) ⟨61028318,3299250415199271208810275,[0,1,2,3,4,6,8,7,5]⟩ := by
  have hp : [0,1,2,3,4,6,8,7,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 61028318 3299250415199271208810275 [0,1,2,3,4,6,8,7,5]
  decide +kernel

theorem row10 : RegisteredMap (stage .c2) ⟨62011358,3299250415199271208810275,[0,1,3,2,4,6,8,7,5]⟩ := by
  have hp : [0,1,3,2,4,6,8,7,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 62011358 3299250415199271208810275 [0,1,3,2,4,6,8,7,5]
  decide +kernel

theorem row11 : RegisteredMap (stage .c2) ⟨62068702,3607389430375303003174691,[2,3,5,6,8,1,0,4,7]⟩ := by
  have hp : [2,3,5,6,8,1,0,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 62068702 3607389430375303003174691 [2,3,5,6,8,1,0,4,7]
  decide +kernel

theorem row12 : RegisteredMap (stage .c2) ⟨62624718,3305157975840939882510115,[0,1,2,3,4,6,5,7,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 62624718 3305157975840939882510115 [0,1,2,3,4,6,5,7,8]
  decide +kernel

theorem row13 : RegisteredMap (stage .c2) ⟨64721870,3597944697778857885759267,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 64721870 3597944697778857885759267 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row14 : RegisteredMap (stage .c2) ⟨65254350,3601486481648209374410531,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 65254350 3601486481648209374410531 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row15 : RegisteredMap (stage .c2) ⟨65745870,3602665920347422178866979,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 65745870 3602665920347422178866979 [0,1,2,3,4,5,6,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
