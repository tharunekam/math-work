import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row16 : RegisteredMap (stage .c2) ⟨65770446,3602667064261727530972963,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 65770446 3602667064261727530972963 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row17 : RegisteredMap (stage .c2) ⟨66237390,3602665920347422178866979,[0,1,2,3,4,6,5,7,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66237390 3602665920347422178866979 [0,1,2,3,4,6,5,7,8]
  decide +kernel

theorem row18 : RegisteredMap (stage .c2) ⟨66294734,3602667064261727530972963,[0,1,2,3,4,6,5,7,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66294734 3602667064261727530972963 [0,1,2,3,4,6,5,7,8]
  decide +kernel

theorem row19 : RegisteredMap (stage .c2) ⟨66687950,3597944697778857885759267,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66687950 3597944697778857885759267 [0,1,3,2,4,5,6,7,8]
  decide +kernel

theorem row20 : RegisteredMap (stage .c2) ⟨66728910,3601486481648209374410531,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66728910 3601486481648209374410531 [0,1,3,2,4,5,6,7,8]
  decide +kernel

theorem row21 : RegisteredMap (stage .c2) ⟨66753486,3602667064261727530972963,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66753486 3602667064261727530972963 [0,1,3,2,4,5,6,7,8]
  decide +kernel

theorem row22 : RegisteredMap (stage .c2) ⟨66786254,3602667064261727530972963,[0,1,3,2,4,6,5,7,8]⟩ := by
  have hp : [0,1,3,2,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66786254 3602667064261727530972963 [0,1,3,2,4,6,5,7,8]
  decide +kernel

theorem row23 : RegisteredMap (stage .c2) ⟨66814926,3305157975840939882510115,[5,6,0,1,7,2,3,8,4]⟩ := by
  have hp : [5,6,0,1,7,2,3,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66814926 3305157975840939882510115 [5,6,0,1,7,2,3,8,4]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
