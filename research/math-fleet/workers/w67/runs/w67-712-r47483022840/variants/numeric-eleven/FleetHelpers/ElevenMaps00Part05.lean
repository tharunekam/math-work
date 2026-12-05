import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row40 : RegisteredMap (stage .c0) ⟨266195361,17916298368255803648833379,[1,0,2,3,5,6,4,7,8]⟩ := by
  have hp : [1,0,2,3,5,6,4,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195361 17916298368255803648833379 [1,0,2,3,5,6,4,7,8]
  decide +kernel

theorem row41 : RegisteredMap (stage .c0) ⟨266195394,15498446729303905697462051,[5,4,0,8,2,3,7,1,6]⟩ := by
  have hp : [5,4,0,8,2,3,7,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195394 15498446729303905697462051 [5,4,0,8,2,3,7,1,6]
  decide +kernel

theorem row42 : RegisteredMap (stage .c0) ⟨266195396,15498446729303905697462051,[5,4,8,0,2,3,7,1,6]⟩ := by
  have hp : [5,4,8,0,2,3,7,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266195396 15498446729303905697462051 [5,4,8,0,2,3,7,1,6]
  decide +kernel

theorem row43 : RegisteredMap (stage .c0) ⟨266219974,2814179579688075508250403,[0,1,7,2,4,5,6,3,8]⟩ := by
  have hp : [0,1,7,2,4,5,6,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266219974 2814179579688075508250403 [0,1,7,2,4,5,6,3,8]
  decide +kernel

theorem row44 : RegisteredMap (stage .c0) ⟨266465734,2814179579688075508250403,[0,1,2,7,4,5,6,3,8]⟩ := by
  have hp : [0,1,2,7,4,5,6,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266465734 2814179579688075508250403 [0,1,2,7,4,5,6,3,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
