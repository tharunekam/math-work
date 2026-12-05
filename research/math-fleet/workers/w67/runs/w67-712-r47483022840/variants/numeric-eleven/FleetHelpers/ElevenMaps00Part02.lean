import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row16 : RegisteredMap (stage .c0) ⟨249181134,2809452601659924991112995,[0,1,7,2,6,4,5,3,8]⟩ := by
  have hp : [0,1,7,2,6,4,5,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 249181134 2809452601659924991112995 [0,1,7,2,6,4,5,3,8]
  decide +kernel

theorem row17 : RegisteredMap (stage .c0) ⟨249418182,8244891811616130649224995,[0,1,2,3,6,4,5,7,8]⟩ := by
  have hp : [0,1,2,3,6,4,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 249418182 8244891811616130649224995 [0,1,2,3,6,4,5,7,8]
  decide +kernel

theorem row18 : RegisteredMap (stage .c0) ⟨249672654,2809452601659924991112995,[0,1,2,7,6,4,5,3,8]⟩ := by
  have hp : [0,1,2,7,6,4,5,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 249672654 2809452601659924991112995 [0,1,2,7,6,4,5,3,8]
  decide +kernel

theorem row19 : RegisteredMap (stage .c0) ⟨257804871,15498446729198069113354083,[0,1,2,3,5,4,6,7,8]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 257804871 15498446729198069113354083 [0,1,2,3,5,4,6,7,8]
  decide +kernel

theorem row20 : RegisteredMap (stage .c0) ⟨257806761,15498446729198069113354083,[1,0,2,3,5,4,6,7,8]⟩ := by
  have hp : [1,0,2,3,5,4,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 257806761 15498446729198069113354083 [1,0,2,3,5,4,6,7,8]
  decide +kernel

theorem row21 : RegisteredMap (stage .c0) ⟨257806790,15498446729303905697462051,[0,1,2,3,5,4,6,7,8]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 257806790 15498446729303905697462051 [0,1,2,3,5,4,6,7,8]
  decide +kernel

theorem row22 : RegisteredMap (stage .c0) ⟨261998151,15498446729198069113354083,[0,1,2,3,5,6,4,7,8]⟩ := by
  have hp : [0,1,2,3,5,6,4,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 261998151 15498446729198069113354083 [0,1,2,3,5,6,4,7,8]
  decide +kernel

theorem row23 : RegisteredMap (stage .c0) ⟨262001049,15498446729198069113354083,[1,0,2,3,5,6,4,7,8]⟩ := by
  have hp : [1,0,2,3,5,6,4,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 262001049 15498446729198069113354083 [1,0,2,3,5,6,4,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
