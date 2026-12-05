import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 12832957382 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c32) ⟨12832957382,953410948549531915555485164293058147,[0,9,2,3,4,5,6,7,1,8]⟩ := by
  change Function.Bijective (permFn 9 [0,9,2,3,4,5,6,7,1,8]) ∧ relabel (permFn 9 [0,9,2,3,4,5,6,7,1,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 12832957382)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs0, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs1 : pairFamily 9 16591053766 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{5,8},{6,7}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c32) ⟨16591053766,953410948549531915555485164293058147,[0,9,2,3,5,4,6,7,1,8]⟩ := by
  change Function.Bijective (permFn 9 [0,9,2,3,5,4,6,7,1,8]) ∧ relabel (permFn 9 [0,9,2,3,5,4,6,7,1,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 16591053766)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs1, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs2 : pairFamily 9 17060809927 =
    {{0,1},{0,2},{0,3},{0,7},{0,8},{1,4},{1,5},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c32) ⟨17060809927,1192094463611175315614417758961004067,[6,4,0,1,2,3,7,9,5,8]⟩ := by
  change Function.Bijective (permFn 9 [6,4,0,1,2,3,7,9,5,8]) ∧ relabel (permFn 9 [6,4,0,1,2,3,7,9,5,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 17060809927)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs2, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs3 : pairFamily 9 17060815769 =
    {{0,1},{0,4},{0,5},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c32) ⟨17060815769,1192094463611175315614417758961004067,[4,6,0,1,2,3,7,9,5,8]⟩ := by
  change Function.Bijective (permFn 9 [4,6,0,1,2,3,7,9,5,8]) ∧ relabel (permFn 9 [4,6,0,1,2,3,7,9,5,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 17060815769)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs3, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs4 : pairFamily 9 17060815814 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c32) ⟨17060815814,950814800120264502385234662842429027,[0,9,2,3,5,6,4,7,1,8]⟩ := by
  change Function.Bijective (permFn 9 [0,9,2,3,5,6,4,7,1,8]) ∧ relabel (permFn 9 [0,9,2,3,5,6,4,7,1,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 17060815814)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs4, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs5 : pairFamily 9 22029532924 =
    {{0,3},{0,4},{0,5},{0,6},{0,7},{0,8},{1,3},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,4},{2,5},{2,6},{2,7},{3,7},{4,8},{5,8},{6,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c32) ⟨22029532924,1192094463611175315614417758961004067,[2,3,6,4,0,1,9,5,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,6,4,0,1,9,5,7,8]) ∧ relabel (permFn 9 [2,3,6,4,0,1,9,5,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 22029532924)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs5, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs6 : pairFamily 9 22043753978 =
    {{0,2},{0,4},{0,5},{0,6},{0,7},{0,8},{1,2},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c32) ⟨22043753978,1192094463611175315614417758961004067,[2,3,4,6,0,1,9,5,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,6,0,1,9,5,7,8]) ∧ relabel (permFn 9 [2,3,4,6,0,1,9,5,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 22043753978)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs6, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs7 : pairFamily 9 22044171513 =
    {{0,1},{0,4},{0,5},{0,6},{0,7},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c32) ⟨22044171513,953410948549531915555485164293058147,[4,5,0,9,2,3,7,1,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,9,2,3,7,1,6,8]) ∧ relabel (permFn 9 [4,5,0,9,2,3,7,1,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 22044171513)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs7, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
