import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs24 : pairFamily 8 262001094 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row24 : RegisteredMap (stage .c0) ⟨262001094,15498446729303905697462051,[0,1,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 262001094)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs24, Literals.family_9_15498446729303905697462051]
  decide +kernel

private theorem pairs25 : pairFamily 8 265146822 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row25 : RegisteredMap (stage .c0) ⟨265146822,8244891811616130649224995,[2,3,4,6,0,1,8,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,6,0,1,8,5,7]) ∧ relabel (permFn 8 [2,3,4,6,0,1,8,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 265146822)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs25, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs26 : pairFamily 8 265671110 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c0) ⟨265671110,8244891811616130649224995,[2,3,4,6,0,8,1,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,6,0,8,1,5,7]) ∧ relabel (permFn 8 [2,3,4,6,0,8,1,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 265671110)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs26, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs27 : pairFamily 8 265933254 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row27 : RegisteredMap (stage .c0) ⟨265933254,8244891811616130649224995,[2,3,4,6,8,0,1,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,6,8,0,1,5,7]) ∧ relabel (permFn 8 [2,3,4,6,8,0,1,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 265933254)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs27, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs28 : pairFamily 8 266129862 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row28 : RegisteredMap (stage .c0) ⟨266129862,8244891811616130649224995,[2,3,6,4,0,1,8,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,6,4,0,1,8,5,7]) ∧ relabel (permFn 8 [2,3,6,4,0,1,8,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 266129862)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs28, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs29 : pairFamily 8 266162630 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row29 : RegisteredMap (stage .c0) ⟨266162630,8244891811616130649224995,[2,3,6,4,0,8,1,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,6,4,0,8,1,5,7]) ∧ relabel (permFn 8 [2,3,6,4,0,8,1,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 266162630)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs29, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs30 : pairFamily 8 266179014 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row30 : RegisteredMap (stage .c0) ⟨266179014,8244891811616130649224995,[2,3,6,4,8,0,1,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,6,4,8,0,1,5,7]) ∧ relabel (permFn 8 [2,3,6,4,8,0,1,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 266179014)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs30, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs31 : pairFamily 8 266191302 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row31 : RegisteredMap (stage .c0) ⟨266191302,15498446729303905697462051,[4,5,0,1,2,3,7,8,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,0,1,2,3,7,8,6]) ∧ relabel (permFn 8 [4,5,0,1,2,3,7,8,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266191302)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs31, Literals.family_9_15498446729303905697462051]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
