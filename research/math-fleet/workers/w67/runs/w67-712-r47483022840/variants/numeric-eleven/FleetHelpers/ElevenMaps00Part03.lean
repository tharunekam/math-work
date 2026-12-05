import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row24 : RegisteredMap (stage .c0) ⟨262001094,15498446729303905697462051,[0,1,2,3,5,6,4,7,8]⟩ := by
  have hp : [0,1,2,3,5,6,4,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 262001094 15498446729303905697462051 [0,1,2,3,5,6,4,7,8]
  decide +kernel

theorem row25 : RegisteredMap (stage .c0) ⟨265146822,8244891811616130649224995,[2,3,4,6,0,1,8,5,7]⟩ := by
  have hp : [2,3,4,6,0,1,8,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 265146822 8244891811616130649224995 [2,3,4,6,0,1,8,5,7]
  decide +kernel

theorem row26 : RegisteredMap (stage .c0) ⟨265671110,8244891811616130649224995,[2,3,4,6,0,8,1,5,7]⟩ := by
  have hp : [2,3,4,6,0,8,1,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 265671110 8244891811616130649224995 [2,3,4,6,0,8,1,5,7]
  decide +kernel

theorem row27 : RegisteredMap (stage .c0) ⟨265933254,8244891811616130649224995,[2,3,4,6,8,0,1,5,7]⟩ := by
  have hp : [2,3,4,6,8,0,1,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 265933254 8244891811616130649224995 [2,3,4,6,8,0,1,5,7]
  decide +kernel

theorem row28 : RegisteredMap (stage .c0) ⟨266129862,8244891811616130649224995,[2,3,6,4,0,1,8,5,7]⟩ := by
  have hp : [2,3,6,4,0,1,8,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266129862 8244891811616130649224995 [2,3,6,4,0,1,8,5,7]
  decide +kernel

theorem row29 : RegisteredMap (stage .c0) ⟨266162630,8244891811616130649224995,[2,3,6,4,0,8,1,5,7]⟩ := by
  have hp : [2,3,6,4,0,8,1,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266162630 8244891811616130649224995 [2,3,6,4,0,8,1,5,7]
  decide +kernel

theorem row30 : RegisteredMap (stage .c0) ⟨266179014,8244891811616130649224995,[2,3,6,4,8,0,1,5,7]⟩ := by
  have hp : [2,3,6,4,8,0,1,5,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266179014 8244891811616130649224995 [2,3,6,4,8,0,1,5,7]
  decide +kernel

theorem row31 : RegisteredMap (stage .c0) ⟨266191302,15498446729303905697462051,[4,5,0,1,2,3,7,8,6]⟩ := by
  have hp : [4,5,0,1,2,3,7,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 266191302 15498446729303905697462051 [4,5,0,1,2,3,7,8,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
