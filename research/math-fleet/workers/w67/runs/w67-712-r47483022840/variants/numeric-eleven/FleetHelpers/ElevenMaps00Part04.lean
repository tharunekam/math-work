import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row32 : RegisteredMap (stage .c0) ⟨266191431,17916298368255803648833379,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266191431 17916298368255803648833379 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row33 : RegisteredMap (stage .c0) ⟨266191943,17916298368255803648833379,[0,1,2,3,5,4,6,7,8]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266191943 17916298368255803648833379 [0,1,2,3,5,4,6,7,8]
  decide +kernel

theorem row34 : RegisteredMap (stage .c0) ⟨266192967,17916298368255803648833379,[0,1,2,3,5,6,4,7,8]⟩ := by
  have hp : [0,1,2,3,5,6,4,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266192967 17916298368255803648833379 [0,1,2,3,5,6,4,7,8]
  decide +kernel

theorem row35 : RegisteredMap (stage .c0) ⟨266195142,15498446729303905697462051,[4,5,0,8,2,3,7,1,6]⟩ := by
  have hp : [4,5,0,8,2,3,7,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195142 15498446729303905697462051 [4,5,0,8,2,3,7,1,6]
  decide +kernel

theorem row36 : RegisteredMap (stage .c0) ⟨266195270,15498446729303905697462051,[4,5,8,0,2,3,7,1,6]⟩ := by
  have hp : [4,5,8,0,2,3,7,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195270 15498446729303905697462051 [4,5,8,0,2,3,7,1,6]
  decide +kernel

theorem row37 : RegisteredMap (stage .c0) ⟨266195334,15498446729303905697462051,[5,4,0,1,2,3,7,8,6]⟩ := by
  have hp : [5,4,0,1,2,3,7,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195334 15498446729303905697462051 [5,4,0,1,2,3,7,8,6]
  decide +kernel

theorem row38 : RegisteredMap (stage .c0) ⟨266195337,17916298368255803648833379,[1,0,2,3,4,5,6,7,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195337 17916298368255803648833379 [1,0,2,3,4,5,6,7,8]
  decide +kernel

theorem row39 : RegisteredMap (stage .c0) ⟨266195345,17916298368255803648833379,[1,0,2,3,5,4,6,7,8]⟩ := by
  have hp : [1,0,2,3,5,4,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195345 17916298368255803648833379 [1,0,2,3,5,4,6,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
