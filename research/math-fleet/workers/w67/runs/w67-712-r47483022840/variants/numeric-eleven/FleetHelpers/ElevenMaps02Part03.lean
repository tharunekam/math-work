import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row24 : RegisteredMap (stage .c2) ⟨66818510,3597944697778857885759267,[2,3,5,6,8,0,1,4,7]⟩ := by
  have hp : [2,3,5,6,8,0,1,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66818510 3597944697778857885759267 [2,3,5,6,8,0,1,4,7]
  decide +kernel

theorem row25 : RegisteredMap (stage .c2) ⟨66818766,3607389430744322298279715,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66818766 3607389430744322298279715 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row26 : RegisteredMap (stage .c2) ⟨66818894,3607389430744322298279715,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66818894 3607389430744322298279715 [0,1,3,2,4,5,6,7,8]
  decide +kernel

theorem row27 : RegisteredMap (stage .c2) ⟨66818958,3305157975840939882510115,[6,5,0,1,7,2,3,8,4]⟩ := by
  have hp : [6,5,0,1,7,2,3,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66818958 3305157975840939882510115 [6,5,0,1,7,2,3,8,4]
  decide +kernel

theorem row28 : RegisteredMap (stage .c2) ⟨66819014,3597944697778857885759267,[3,2,5,6,8,0,1,4,7]⟩ := by
  have hp : [3,2,5,6,8,0,1,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66819014 3597944697778857885759267 [3,2,5,6,8,0,1,4,7]
  decide +kernel

theorem row29 : RegisteredMap (stage .c2) ⟨66819018,3607389430744322298279715,[1,0,2,3,4,5,6,7,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66819018 3607389430744322298279715 [1,0,2,3,4,5,6,7,8]
  decide +kernel

theorem row30 : RegisteredMap (stage .c2) ⟨66819020,3607389430744322298279715,[1,0,3,2,4,5,6,7,8]⟩ := by
  have hp : [1,0,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 66819020 3607389430744322298279715 [1,0,3,2,4,5,6,7,8]
  decide +kernel

theorem row31 : RegisteredMap (stage .c2) ⟨249140174,2809452601659924991112995,[2,3,4,5,8,0,1,6,7]⟩ := by
  have hp : [2,3,4,5,8,0,1,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 249140174 2809452601659924991112995 [2,3,4,5,8,0,1,6,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
