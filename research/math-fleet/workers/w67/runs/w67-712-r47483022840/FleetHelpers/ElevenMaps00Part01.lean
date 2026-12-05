import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 8 198530518 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,4},{2,6},{3,4},{3,6},{4,5},{4,6},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c0) ⟨198530518,2814179579688075508250403,[2,3,4,5,0,8,1,6,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,5,0,8,1,6,7]) ∧ relabel (permFn 8 [2,3,4,5,0,8,1,6,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 198530518)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs8, Literals.family_9_2814179579688075508250403]
  decide +kernel

private theorem pairs9 : pairFamily 8 198587862 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,3},{2,7},{3,4},{3,6},{4,5},{4,6},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c0) ⟨198587862,2809452601659924991112995,[0,1,7,2,4,6,5,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,7,2,4,6,5,3,8]) ∧ relabel (permFn 8 [0,1,7,2,4,6,5,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 198587862)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs9, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs10 : pairFamily 8 199086534 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c0) ⟨199086534,8244891811616130649224995,[0,1,2,3,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,6,5,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 199086534)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs10, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs11 : pairFamily 8 199325142 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,3},{2,4},{2,6},{3,7},{4,5},{4,6},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c0) ⟨199325142,2809452601659924991112995,[0,1,2,7,4,6,5,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,7,4,6,5,3,8]) ∧ relabel (permFn 8 [0,1,2,7,4,6,5,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 199325142)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs11, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs12 : pairFamily 8 232639559 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c0) ⟨232639559,15498446729198069113354083,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 232639559)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs12, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs13 : pairFamily 8 232640945 =
    {{0,1},{0,5},{0,6},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c0) ⟨232640945,15498446729198069113354083,[1,0,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [1,0,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 232640945)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs13, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs14 : pairFamily 8 232640966 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c0) ⟨232640966,15498446729303905697462051,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 232640966)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs14, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs15 : pairFamily 8 249140174 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row15 : RegisteredMap (stage .c0) ⟨249140174,2814179579688075508250403,[2,3,4,5,8,0,1,6,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,5,8,0,1,6,7]) ∧ relabel (permFn 8 [2,3,4,5,8,0,1,6,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 249140174)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs15, Literals.family_9_2814179579688075508250403]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
