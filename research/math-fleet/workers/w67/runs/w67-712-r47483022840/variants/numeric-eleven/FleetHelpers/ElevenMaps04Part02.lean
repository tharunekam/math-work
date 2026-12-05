import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row16 : RegisteredMap (stage .c4) ⟨251546057,3597944697778857885759267,[2,4,7,0,5,8,1,6,3]⟩ := by
  have hp : [2,4,7,0,5,8,1,6,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251546057 3597944697778857885759267 [2,4,7,0,5,8,1,6,3]
  decide +kernel

theorem row17 : RegisteredMap (stage .c4) ⟨251562441,3607389430744322298279715,[0,7,8,5,3,4,6,2,1]⟩ := by
  have hp : [0,7,8,5,3,4,6,2,1].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251562441 3607389430744322298279715 [0,7,8,5,3,4,6,2,1]
  decide +kernel

theorem row18 : RegisteredMap (stage .c4) ⟨251576777,3602667064261727530972963,[5,8,4,2,0,7,3,1,6]⟩ := by
  have hp : [5,8,4,2,0,7,3,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251576777 3602667064261727530972963 [5,8,4,2,0,7,3,1,6]
  decide +kernel

theorem row19 : RegisteredMap (stage .c4) ⟨251578569,3602667064261727530972963,[5,8,4,3,0,7,2,1,6]⟩ := by
  have hp : [5,8,4,3,0,7,2,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578569 3602667064261727530972963 [5,8,4,3,0,7,2,1,6]
  decide +kernel

theorem row20 : RegisteredMap (stage .c4) ⟨251578697,3305157975840939882510115,[5,8,4,2,0,7,3,1,6]⟩ := by
  have hp : [5,8,4,2,0,7,3,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578697 3305157975840939882510115 [5,8,4,2,0,7,3,1,6]
  decide +kernel

theorem row21 : RegisteredMap (stage .c4) ⟨251578758,15309555393735663058483043,[5,4,1,0,8,3,7,2,6]⟩ := by
  have hp : [5,4,1,0,8,3,7,2,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578758 15309555393735663058483043 [5,4,1,0,8,3,7,2,6]
  decide +kernel

theorem row22 : RegisteredMap (stage .c4) ⟨251578761,17502505297259290625436499,[3,2,5,4,0,1,7,8,6]⟩ := by
  have hp : [3,2,5,4,0,1,7,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578761 17502505297259290625436499 [3,2,5,4,0,1,7,8,6]
  decide +kernel

theorem row23 : RegisteredMap (stage .c4) ⟨251578769,17502505297404142623390547,[3,2,5,4,8,0,7,1,6]⟩ := by
  have hp : [3,2,5,4,8,0,7,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578769 17502505297404142623390547 [3,2,5,4,8,0,7,1,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
