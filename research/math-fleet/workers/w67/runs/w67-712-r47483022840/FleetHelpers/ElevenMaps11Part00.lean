import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08

namespace FleetHelpers.ElevenBroadCases.Check11
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 39992519510 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{1,8},{2,4},{2,6},{2,7},{2,8},{3,4},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,8},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c11) ⟨39992519510,1192094463611175315614417776173362851,[1,0,2,3,4,6,5,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,6,5,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,4,6,5,7,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 39992519510)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs0, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs1 : pairFamily 9 46690427718 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c11) ⟨46690427718,953410948549531915555485164293058147,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 46690427718)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368255803648833379, pairs1, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs2 : pairFamily 9 48833588054 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{1,8},{2,4},{2,6},{2,8},{3,4},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c11) ⟨48833588054,1228997713662599815307684696289963683,[3,2,4,5,0,8,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [3,2,4,5,0,8,1,6,9,7]) ∧ relabel (permFn 9 [3,2,4,5,0,8,1,6,9,7]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 48833588054)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_17916298368255803648833379, pairs2, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs3 : pairFamily 9 48833817430 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{1,8},{2,3},{2,7},{2,8},{3,4},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c11) ⟨48833817430,1192094463611175315614417776173362851,[1,0,7,2,4,6,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,7,2,4,6,5,3,9,8]) ∧ relabel (permFn 9 [1,0,7,2,4,6,5,3,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 48833817430)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs3, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs4 : pairFamily 9 48839912278 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{1,8},{2,3},{2,4},{2,6},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c11) ⟨48839912278,1192094463611175315614417776173362851,[1,0,2,7,4,6,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,7,4,6,5,3,9,8]) ∧ relabel (permFn 9 [1,0,2,7,4,6,5,3,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 48839912278)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs4, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs5 : pairFamily 9 52873098086 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{1,8},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,7},{3,8},{4,5},{4,6},{5,6},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c11) ⟨52873098086,1192094463611175315614417776173362851,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 52873098086)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs5, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs6 : pairFamily 9 55271715686 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{1,8},{2,4},{2,5},{2,8},{3,4},{3,5},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c11) ⟨55271715686,1228997713662599815307684696289963683,[3,2,4,5,0,1,8,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [3,2,4,5,0,1,8,6,9,7]) ∧ relabel (permFn 9 [3,2,4,5,0,1,8,6,9,7]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 55271715686)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_17916298368255803648833379, pairs6, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs7 : pairFamily 9 55272076134 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{1,8},{2,3},{2,7},{2,8},{3,4},{3,5},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c11) ⟨55272076134,1192094463611175315614417776173362851,[1,0,7,2,4,5,6,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,7,2,4,5,6,3,9,8]) ∧ relabel (permFn 9 [1,0,7,2,4,5,6,3,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 55272076134)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs7, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check11
