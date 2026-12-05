import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c0) ⟨198530518,2814179579688075508250403,[2,3,4,5,0,8,1,6,7]⟩ := by
  have hp : [2,3,4,5,0,8,1,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 198530518 2814179579688075508250403 [2,3,4,5,0,8,1,6,7]
  decide +kernel

theorem row9 : RegisteredMap (stage .c0) ⟨198587862,2809452601659924991112995,[0,1,7,2,4,6,5,3,8]⟩ := by
  have hp : [0,1,7,2,4,6,5,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 198587862 2809452601659924991112995 [0,1,7,2,4,6,5,3,8]
  decide +kernel

theorem row10 : RegisteredMap (stage .c0) ⟨199086534,8244891811616130649224995,[0,1,2,3,4,6,5,7,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 199086534 8244891811616130649224995 [0,1,2,3,4,6,5,7,8]
  decide +kernel

theorem row11 : RegisteredMap (stage .c0) ⟨199325142,2809452601659924991112995,[0,1,2,7,4,6,5,3,8]⟩ := by
  have hp : [0,1,2,7,4,6,5,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 199325142 2809452601659924991112995 [0,1,2,7,4,6,5,3,8]
  decide +kernel

theorem row12 : RegisteredMap (stage .c0) ⟨232639559,15498446729198069113354083,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 232639559 15498446729198069113354083 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row13 : RegisteredMap (stage .c0) ⟨232640945,15498446729198069113354083,[1,0,2,3,4,5,6,7,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 232640945 15498446729198069113354083 [1,0,2,3,4,5,6,7,8]
  decide +kernel

theorem row14 : RegisteredMap (stage .c0) ⟨232640966,15498446729303905697462051,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 232640966 15498446729303905697462051 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row15 : RegisteredMap (stage .c0) ⟨249140174,2814179579688075508250403,[2,3,4,5,8,0,1,6,7]⟩ := by
  have hp : [2,3,4,5,8,0,1,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 249140174 2814179579688075508250403 [2,3,4,5,8,0,1,6,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
