import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals05

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs16 : pairFamily 8 251546057 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row16 : RegisteredMap (stage .c4) ⟨251546057,3597944697778857885759267,[2,4,7,0,5,8,1,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,6,3]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,6,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 251546057)) =
    family 9 3597944697778857885759267
  rw [Literals.family_8_27350347158519187, pairs16, Literals.family_9_3597944697778857885759267]
  decide +kernel

private theorem pairs17 : pairFamily 8 251562441 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c4) ⟨251562441,3607389430744322298279715,[0,7,8,5,3,4,6,2,1]⟩ := by
  change Function.Bijective (permFn 8 [0,7,8,5,3,4,6,2,1]) ∧ relabel (permFn 8 [0,7,8,5,3,4,6,2,1]) (extend
    (family 8 27350347158519187) (pairFamily 8 251562441)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_27350347158519187, pairs17, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs18 : pairFamily 8 251576777 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row18 : RegisteredMap (stage .c4) ⟨251576777,3602667064261727530972963,[5,8,4,2,0,7,3,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,8,4,2,0,7,3,1,6]) ∧ relabel (permFn 8 [5,8,4,2,0,7,3,1,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251576777)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_27350347158519187, pairs18, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs19 : pairFamily 8 251578569 =
    {{0,1},{0,4},{0,7},{1,2},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row19 : RegisteredMap (stage .c4) ⟨251578569,3602667064261727530972963,[5,8,4,3,0,7,2,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,8,4,3,0,7,2,1,6]) ∧ relabel (permFn 8 [5,8,4,3,0,7,2,1,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578569)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_27350347158519187, pairs19, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs20 : pairFamily 8 251578697 =
    {{0,1},{0,4},{0,7},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row20 : RegisteredMap (stage .c4) ⟨251578697,3305157975840939882510115,[5,8,4,2,0,7,3,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,8,4,2,0,7,3,1,6]) ∧ relabel (permFn 8 [5,8,4,2,0,7,3,1,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578697)) =
    family 9 3305157975840939882510115
  rw [Literals.family_8_27350347158519187, pairs20, Literals.family_9_3305157975840939882510115]
  decide +kernel

private theorem pairs21 : pairFamily 8 251578758 =
    {{0,2},{0,3},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row21 : RegisteredMap (stage .c4) ⟨251578758,15309555393735663058483043,[5,4,1,0,8,3,7,2,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,0,8,3,7,2,6]) ∧ relabel (permFn 8 [5,4,1,0,8,3,7,2,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578758)) =
    family 9 15309555393735663058483043
  rw [Literals.family_8_27350347158519187, pairs21, Literals.family_9_15309555393735663058483043]
  decide +kernel

private theorem pairs22 : pairFamily 8 251578761 =
    {{0,1},{0,4},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c4) ⟨251578761,17502505297259290625436499,[3,2,5,4,0,1,7,8,6]⟩ := by
  change Function.Bijective (permFn 8 [3,2,5,4,0,1,7,8,6]) ∧ relabel (permFn 8 [3,2,5,4,0,1,7,8,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578761)) =
    family 9 17502505297259290625436499
  rw [Literals.family_8_27350347158519187, pairs22, Literals.family_9_17502505297259290625436499]
  decide +kernel

private theorem pairs23 : pairFamily 8 251578769 =
    {{0,1},{0,5},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row23 : RegisteredMap (stage .c4) ⟨251578769,17502505297404142623390547,[3,2,5,4,8,0,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [3,2,5,4,8,0,7,1,6]) ∧ relabel (permFn 8 [3,2,5,4,8,0,7,1,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578769)) =
    family 9 17502505297404142623390547
  rw [Literals.family_8_27350347158519187, pairs23, Literals.family_9_17502505297404142623390547]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
