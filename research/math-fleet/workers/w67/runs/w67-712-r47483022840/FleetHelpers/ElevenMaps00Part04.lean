import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs32 : pairFamily 8 266191431 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row32 : RegisteredMap (stage .c0) ⟨266191431,17916298368255803648833379,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266191431)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs32, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs33 : pairFamily 8 266191943 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row33 : RegisteredMap (stage .c0) ⟨266191943,17916298368255803648833379,[0,1,2,3,5,4,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,4,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,4,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266191943)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs33, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs34 : pairFamily 8 266192967 =
    {{0,1},{0,2},{0,3},{0,7},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row34 : RegisteredMap (stage .c0) ⟨266192967,17916298368255803648833379,[0,1,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266192967)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs34, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs35 : pairFamily 8 266195142 =
    {{0,2},{0,3},{0,7},{1,2},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row35 : RegisteredMap (stage .c0) ⟨266195142,15498446729303905697462051,[4,5,0,8,2,3,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,0,8,2,3,7,1,6]) ∧ relabel (permFn 8 [4,5,0,8,2,3,7,1,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195142)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs35, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs36 : pairFamily 8 266195270 =
    {{0,2},{0,3},{0,7},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row36 : RegisteredMap (stage .c0) ⟨266195270,15498446729303905697462051,[4,5,8,0,2,3,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,8,0,2,3,7,1,6]) ∧ relabel (permFn 8 [4,5,8,0,2,3,7,1,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195270)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs36, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs37 : pairFamily 8 266195334 =
    {{0,2},{0,3},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row37 : RegisteredMap (stage .c0) ⟨266195334,15498446729303905697462051,[5,4,0,1,2,3,7,8,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,0,1,2,3,7,8,6]) ∧ relabel (permFn 8 [5,4,0,1,2,3,7,8,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195334)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs37, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs38 : pairFamily 8 266195337 =
    {{0,1},{0,4},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row38 : RegisteredMap (stage .c0) ⟨266195337,17916298368255803648833379,[1,0,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [1,0,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195337)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs38, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs39 : pairFamily 8 266195345 =
    {{0,1},{0,5},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row39 : RegisteredMap (stage .c0) ⟨266195345,17916298368255803648833379,[1,0,2,3,5,4,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,5,4,6,7,8]) ∧ relabel (permFn 8 [1,0,2,3,5,4,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195345)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs39, Literals.family_9_17916298368255803648833379]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
