import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals04

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs24 : pairFamily 8 66818510 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row24 : RegisteredMap (stage .c2) ⟨66818510,3597944697778857885759267,[2,3,5,6,8,0,1,4,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,6,8,0,1,4,7]) ∧ relabel (permFn 8 [2,3,5,6,8,0,1,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 66818510)) =
    family 9 3597944697778857885759267
  rw [Literals.family_8_30738491954281379, pairs24, Literals.family_9_3597944697778857885759267]
  decide +kernel

private theorem pairs25 : pairFamily 8 66818766 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row25 : RegisteredMap (stage .c2) ⟨66818766,3607389430744322298279715,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66818766)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_30738491954281379, pairs25, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs26 : pairFamily 8 66818894 =
    {{0,2},{0,3},{0,4},{0,7},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c2) ⟨66818894,3607389430744322298279715,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66818894)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_30738491954281379, pairs26, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs27 : pairFamily 8 66818958 =
    {{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row27 : RegisteredMap (stage .c2) ⟨66818958,3305157975840939882510115,[6,5,0,1,7,2,3,8,4]⟩ := by
  change Function.Bijective (permFn 8 [6,5,0,1,7,2,3,8,4]) ∧ relabel (permFn 8 [6,5,0,1,7,2,3,8,4]) (extend
    (family 8 30738491954281379) (pairFamily 8 66818958)) =
    family 9 3305157975840939882510115
  rw [Literals.family_8_30738491954281379, pairs27, Literals.family_9_3305157975840939882510115]
  decide +kernel

private theorem pairs28 : pairFamily 8 66819014 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row28 : RegisteredMap (stage .c2) ⟨66819014,3597944697778857885759267,[3,2,5,6,8,0,1,4,7]⟩ := by
  change Function.Bijective (permFn 8 [3,2,5,6,8,0,1,4,7]) ∧ relabel (permFn 8 [3,2,5,6,8,0,1,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 66819014)) =
    family 9 3597944697778857885759267
  rw [Literals.family_8_30738491954281379, pairs28, Literals.family_9_3597944697778857885759267]
  decide +kernel

private theorem pairs29 : pairFamily 8 66819018 =
    {{0,2},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row29 : RegisteredMap (stage .c2) ⟨66819018,3607389430744322298279715,[1,0,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [1,0,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66819018)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_30738491954281379, pairs29, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs30 : pairFamily 8 66819020 =
    {{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row30 : RegisteredMap (stage .c2) ⟨66819020,3607389430744322298279715,[1,0,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [1,0,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [1,0,3,2,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66819020)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_30738491954281379, pairs30, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs31 : pairFamily 8 249140174 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row31 : RegisteredMap (stage .c2) ⟨249140174,2809452601659924991112995,[2,3,4,5,8,0,1,6,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,5,8,0,1,6,7]) ∧ relabel (permFn 8 [2,3,4,5,8,0,1,6,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 249140174)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_30738491954281379, pairs31, Literals.family_9_2809452601659924991112995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
