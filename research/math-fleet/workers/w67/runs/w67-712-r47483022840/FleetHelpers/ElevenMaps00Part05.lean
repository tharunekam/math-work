import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs40 : pairFamily 8 266195361 =
    {{0,1},{0,6},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row40 : RegisteredMap (stage .c0) ⟨266195361,17916298368255803648833379,[1,0,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [1,0,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195361)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs40, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs41 : pairFamily 8 266195394 =
    {{0,2},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row41 : RegisteredMap (stage .c0) ⟨266195394,15498446729303905697462051,[5,4,0,8,2,3,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,0,8,2,3,7,1,6]) ∧ relabel (permFn 8 [5,4,0,8,2,3,7,1,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195394)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs41, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs42 : pairFamily 8 266195396 =
    {{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row42 : RegisteredMap (stage .c0) ⟨266195396,15498446729303905697462051,[5,4,8,0,2,3,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,8,0,2,3,7,1,6]) ∧ relabel (permFn 8 [5,4,8,0,2,3,7,1,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195396)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs42, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs43 : pairFamily 8 266219974 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,3},{2,7},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row43 : RegisteredMap (stage .c0) ⟨266219974,2814179579688075508250403,[0,1,7,2,4,5,6,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,7,2,4,5,6,3,8]) ∧ relabel (permFn 8 [0,1,7,2,4,5,6,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266219974)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs43, Literals.family_9_2814179579688075508250403]
  decide +kernel

private theorem pairs44 : pairFamily 8 266465734 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,3},{2,4},{2,5},{2,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row44 : RegisteredMap (stage .c0) ⟨266465734,2814179579688075508250403,[0,1,2,7,4,5,6,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,7,4,5,6,3,8]) ∧ relabel (permFn 8 [0,1,2,7,4,5,6,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266465734)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs44, Literals.family_9_2814179579688075508250403]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
