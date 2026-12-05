import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals03

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs16 : pairFamily 8 65770446 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row16 : RegisteredMap (stage .c2) ⟨65770446,3602667064261727530972963,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 65770446)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_30738491954281379, pairs16, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs17 : pairFamily 8 66237390 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,5},{2,7},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c2) ⟨66237390,3602665920347422178866979,[0,1,2,3,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,6,5,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66237390)) =
    family 9 3602665920347422178866979
  rw [Literals.family_8_30738491954281379, pairs17, Literals.family_9_3602665920347422178866979]
  decide +kernel

private theorem pairs18 : pairFamily 8 66294734 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row18 : RegisteredMap (stage .c2) ⟨66294734,3602667064261727530972963,[0,1,2,3,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,6,5,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66294734)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_30738491954281379, pairs18, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs19 : pairFamily 8 66687950 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row19 : RegisteredMap (stage .c2) ⟨66687950,3597944697778857885759267,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66687950)) =
    family 9 3597944697778857885759267
  rw [Literals.family_8_30738491954281379, pairs19, Literals.family_9_3597944697778857885759267]
  decide +kernel

private theorem pairs20 : pairFamily 8 66728910 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row20 : RegisteredMap (stage .c2) ⟨66728910,3601486481648209374410531,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66728910)) =
    family 9 3601486481648209374410531
  rw [Literals.family_8_30738491954281379, pairs20, Literals.family_9_3601486481648209374410531]
  decide +kernel

private theorem pairs21 : pairFamily 8 66753486 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row21 : RegisteredMap (stage .c2) ⟨66753486,3602667064261727530972963,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66753486)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_30738491954281379, pairs21, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs22 : pairFamily 8 66786254 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c2) ⟨66786254,3602667064261727530972963,[0,1,3,2,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,6,5,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 66786254)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_30738491954281379, pairs22, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs23 : pairFamily 8 66814926 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row23 : RegisteredMap (stage .c2) ⟨66814926,3305157975840939882510115,[5,6,0,1,7,2,3,8,4]⟩ := by
  change Function.Bijective (permFn 8 [5,6,0,1,7,2,3,8,4]) ∧ relabel (permFn 8 [5,6,0,1,7,2,3,8,4]) (extend
    (family 8 30738491954281379) (pairFamily 8 66814926)) =
    family 9 3305157975840939882510115
  rw [Literals.family_8_30738491954281379, pairs23, Literals.family_9_3305157975840939882510115]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
