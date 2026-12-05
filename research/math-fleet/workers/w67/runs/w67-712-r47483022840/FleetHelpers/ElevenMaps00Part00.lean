import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 49207782 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c0) ⟨49207782,2809452601659924991112995,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 49207782)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs0, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs1 : pairFamily 8 49763798 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,4},{2,6},{2,7},{3,4},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c0) ⟨49763798,2809452601659924991112995,[0,1,2,3,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,6,5,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 49763798)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs1, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs2 : pairFamily 8 50041806 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c0) ⟨50041806,2809452601659924991112995,[0,1,2,3,6,4,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,6,4,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,6,4,5,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 50041806)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs2, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs3 : pairFamily 8 50319814 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c0) ⟨50319814,2814179579688075508250403,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 50319814)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs3, Literals.family_9_2814179579688075508250403]
  decide +kernel

private theorem pairs4 : pairFamily 8 130865638 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c0) ⟨130865638,2814179579688075508250403,[2,3,4,5,0,1,8,6,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,5,0,1,8,6,7]) ∧ relabel (permFn 8 [2,3,4,5,0,1,8,6,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 130865638)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs4, Literals.family_9_2814179579688075508250403]
  decide +kernel

private theorem pairs5 : pairFamily 8 130955750 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,3},{2,7},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c0) ⟨130955750,2809452601659924991112995,[0,1,7,2,4,5,6,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,7,2,4,5,6,3,8]) ∧ relabel (permFn 8 [0,1,7,2,4,5,6,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 130955750)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs5, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs6 : pairFamily 8 131977670 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c0) ⟨131977670,8244891811616130649224995,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 131977670)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs6, Literals.family_9_8244891811616130649224995]
  decide +kernel

private theorem pairs7 : pairFamily 8 132184550 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,3},{2,4},{2,5},{3,7},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c0) ⟨132184550,2809452601659924991112995,[0,1,2,7,4,5,6,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,7,4,5,6,3,8]) ∧ relabel (permFn 8 [0,1,2,7,4,5,6,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 132184550)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs7, Literals.family_9_2809452601659924991112995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
