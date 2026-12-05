import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals06

namespace FleetHelpers.ElevenBroadCases.Check5
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 130865638 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c5) ⟨130865638,3299250415199271208810275,[2,7,6,5,0,1,8,4,3]⟩ := by
  change Function.Bijective (permFn 8 [2,7,6,5,0,1,8,4,3]) ∧ relabel (permFn 8 [2,7,6,5,0,1,8,4,3]) (extend
    (family 8 57735883567118771) (pairFamily 8 130865638)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_57735883567118771, pairs0, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs1 : pairFamily 8 130890214 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,3},{2,6},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c5) ⟨130890214,9600207722707406534144819,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 57735883567118771) (pairFamily 8 130890214)) =
    family 9 9600207722707406534144819
  rw [Literals.family_8_57735883567118771, pairs1, Literals.family_9_9600207722707406534144819]
  decide +kernel

private theorem pairs2 : pairFamily 8 131017190 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{2,3},{2,6},{2,7},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c5) ⟨131017190,9600207722707406534144819,[0,7,1,4,3,6,5,8,2]⟩ := by
  change Function.Bijective (permFn 8 [0,7,1,4,3,6,5,8,2]) ∧ relabel (permFn 8 [0,7,1,4,3,6,5,8,2]) (extend
    (family 8 57735883567118771) (pairFamily 8 131017190)) =
    family 9 9600207722707406534144819
  rw [Literals.family_8_57735883567118771, pairs2, Literals.family_9_9600207722707406534144819]
  decide +kernel

private theorem pairs3 : pairFamily 8 131021158 =
    {{0,2},{0,3},{0,6},{0,7},{1,3},{1,6},{1,7},{2,3},{2,6},{2,7},{3,4},{3,5},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c5) ⟨131021158,9600207722707406534144819,[0,2,8,4,3,6,5,1,7]⟩ := by
  change Function.Bijective (permFn 8 [0,2,8,4,3,6,5,1,7]) ∧ relabel (permFn 8 [0,2,8,4,3,6,5,1,7]) (extend
    (family 8 57735883567118771) (pairFamily 8 131021158)) =
    family 9 9600207722707406534144819
  rw [Literals.family_8_57735883567118771, pairs3, Literals.family_9_9600207722707406534144819]
  decide +kernel

private theorem pairs4 : pairFamily 8 131914182 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c5) ⟨131914182,3607389430375303003174691,[5,4,1,0,2,3,7,8,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,0,2,3,7,8,6]) ∧ relabel (permFn 8 [5,4,1,0,2,3,7,8,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 131914182)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_57735883567118771, pairs4, Literals.family_9_3607389430375303003174691]
  decide +kernel

private theorem pairs5 : pairFamily 8 131914210 =
    {{0,2},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c5) ⟨131914210,3607389430375303003174691,[5,4,1,7,2,3,0,8,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,7,2,3,0,8,6]) ∧ relabel (permFn 8 [5,4,1,7,2,3,0,8,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 131914210)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_57735883567118771, pairs5, Literals.family_9_3607389430375303003174691]
  decide +kernel

private theorem pairs6 : pairFamily 8 149368310 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{2,3},{2,6},{2,7},{3,4},{3,7},{4,5},{4,6},{6,7}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c5) ⟨149368310,3601486481648209374410531,[2,4,7,0,5,8,1,3,6]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,3,6]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,3,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 149368310)) =
    family 9 3601486481648209374410531
  rw [Literals.family_8_57735883567118771, pairs6, Literals.family_9_3601486481648209374410531]
  decide +kernel

private theorem pairs7 : pairFamily 8 174795758 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{2,3},{2,6},{2,7},{3,5},{3,7},{4,5},{5,6},{6,7}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c5) ⟨174795758,3601486481648209374410531,[2,4,7,0,8,5,1,3,6]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,8,5,1,3,6]) ∧ relabel (permFn 8 [2,4,7,0,8,5,1,3,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 174795758)) =
    family 9 3601486481648209374410531
  rw [Literals.family_8_57735883567118771, pairs7, Literals.family_9_3601486481648209374410531]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check5
