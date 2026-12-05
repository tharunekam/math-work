import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs64 : pairFamily 9 49033031518 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,7},{2,8},{3,6},{3,8},{4,6},{4,8},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row64 : RegisteredMap (stage .c32) ⟨49033031518,950814800120264502385234662842429027,[2,3,4,5,0,9,1,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,9,1,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,0,9,1,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 49033031518)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs64, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs65 : pairFamily 9 49041157982 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,6},{2,8},{3,7},{3,8},{4,6},{4,8},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row65 : RegisteredMap (stage .c32) ⟨49041157982,950814800120264502385234662842429027,[2,3,5,4,0,9,1,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,0,9,1,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,0,9,1,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 49041157982)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs65, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs66 : pairFamily 9 49041420126 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,7},{2,8},{3,7},{3,8},{4,6},{4,8},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row66 : RegisteredMap (stage .c32) ⟨49041420126,953410948549531915555485164293058147,[2,3,5,6,0,9,1,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,0,9,1,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,0,9,1,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 49041420126)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs66, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs67 : pairFamily 9 52873081702 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,7},{3,8},{4,5},{4,6},{5,6},{6,8},{7,8}} := by decide +kernel
theorem row67 : RegisteredMap (stage .c32) ⟨52873081702,1192094463611175315614417758961004067,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 52873081702)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs67, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs68 : pairFamily 9 53269411694 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,5},{2,7},{2,8},{3,7},{3,8},{4,5},{4,8},{5,6},{6,8},{7,8}} := by decide +kernel
theorem row68 : RegisteredMap (stage .c32) ⟨53269411694,953410948549531915555485164293058147,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,1,9,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,0,1,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 53269411694)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs68, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs69 : pairFamily 9 53273474926 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,7},{2,8},{3,5},{3,7},{3,8},{4,5},{4,8},{5,6},{6,8},{7,8}} := by decide +kernel
theorem row69 : RegisteredMap (stage .c32) ⟨53273474926,953410948549531915555485164293058147,[2,3,5,4,0,1,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,0,1,9,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,0,1,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 53273474926)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs69, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs70 : pairFamily 9 53273573230 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,5},{2,7},{2,8},{3,5},{3,7},{3,8},{4,5},{4,8},{5,6},{6,8},{7,8}} := by decide +kernel
theorem row70 : RegisteredMap (stage .c32) ⟨53273573230,950814800120264502385234662842429027,[2,3,5,6,0,1,9,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,0,1,9,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,0,1,9,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 53273573230)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs70, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs71 : pairFamily 9 55271699302 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{2,8},{3,4},{3,5},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row71 : RegisteredMap (stage .c32) ⟨55271699302,1228997713655666791015021698410589859,[2,3,4,5,0,1,8,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,1,8,6,9,7]) ∧ relabel (permFn 9 [2,3,4,5,0,1,8,6,9,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55271699302)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs71, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
