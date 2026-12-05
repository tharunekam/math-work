import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs16 : pairFamily 8 249181134 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,7},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row16 : RegisteredMap (stage .c0) ⟨249181134,2809452601659924991112995,[0,1,7,2,6,4,5,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,7,2,6,4,5,3,8]) ∧ relabel (permFn 8 [0,1,7,2,6,4,5,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 249181134)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs16, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs17 : pairFamily 8 249418182 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c0) ⟨249418182,8244891811616130649224995,[0,1,2,3,6,4,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,6,4,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,6,4,5,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 249418182)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs17, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs18 : pairFamily 8 249672654 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,5},{2,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row18 : RegisteredMap (stage .c0) ⟨249672654,2809452601659924991112995,[0,1,2,7,6,4,5,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,7,6,4,5,3,8]) ∧ relabel (permFn 8 [0,1,2,7,6,4,5,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 249672654)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs18, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs19 : pairFamily 8 257804871 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row19 : RegisteredMap (stage .c0) ⟨257804871,15498446729198069113354083,[0,1,2,3,5,4,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,4,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,4,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 257804871)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs19, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs20 : pairFamily 8 257806761 =
    {{0,1},{0,4},{0,6},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row20 : RegisteredMap (stage .c0) ⟨257806761,15498446729198069113354083,[1,0,2,3,5,4,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,5,4,6,7,8]) ∧ relabel (permFn 8 [1,0,2,3,5,4,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 257806761)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs20, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs21 : pairFamily 8 257806790 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row21 : RegisteredMap (stage .c0) ⟨257806790,15498446729303905697462051,[0,1,2,3,5,4,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,4,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,4,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 257806790)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs21, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs22 : pairFamily 8 261998151 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c0) ⟨261998151,15498446729198069113354083,[0,1,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 261998151)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs22, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs23 : pairFamily 8 262001049 =
    {{0,1},{0,4},{0,5},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row23 : RegisteredMap (stage .c0) ⟨262001049,15498446729198069113354083,[1,0,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [1,0,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 262001049)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs23, Literals.family_9_15498446729198069113354083]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
