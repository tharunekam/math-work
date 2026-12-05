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

private theorem pairs80 : pairFamily 9 56341609334 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,4},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row80 : RegisteredMap (stage .c32) ⟨56341609334,950814800120264502385234662842429027,[2,3,4,5,1,0,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,1,0,9,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,1,0,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56341609334)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs80, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs81 : pairFamily 9 56355830646 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,3},{2,4},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row81 : RegisteredMap (stage .c32) ⟨56355830646,950814800120264502385234662842429027,[2,3,5,4,1,0,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,1,0,9,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,1,0,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56355830646)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs81, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs82 : pairFamily 9 56356289398 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row82 : RegisteredMap (stage .c32) ⟨56356289398,953410948549531915555485164293058147,[2,3,5,6,1,0,9,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,1,0,9,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,1,0,9,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56356289398)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs82, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs83 : pairFamily 9 56403901625 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row83 : RegisteredMap (stage .c32) ⟨56403901625,950814800120264502385234662842429027,[4,5,0,9,2,3,7,1,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,9,2,3,7,1,6,8]) ∧ relabel (permFn 9 [4,5,0,9,2,3,7,1,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56403901625)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs83, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs84 : pairFamily 9 56403909753 =
    {{0,1},{0,4},{0,5},{0,6},{0,7},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row84 : RegisteredMap (stage .c32) ⟨56403909753,950814800120264502385234662842429027,[5,4,0,9,2,3,7,1,6,8]⟩ := by
  change Function.Bijective (permFn 9 [5,4,0,9,2,3,7,1,6,8]) ∧ relabel (permFn 9 [5,4,0,9,2,3,7,1,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56403909753)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs84, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs85 : pairFamily 9 56403909817 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row85 : RegisteredMap (stage .c32) ⟨56403909817,953410948549531915555485164293058147,[5,6,0,9,2,3,7,1,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,0,9,2,3,7,1,4,8]) ∧ relabel (permFn 9 [5,6,0,9,2,3,7,1,4,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56403909817)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs85, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs86 : pairFamily 9 56404524410 =
    {{0,2},{0,4},{0,5},{0,6},{0,7},{1,2},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row86 : RegisteredMap (stage .c32) ⟨56404524410,1228997713655666791015021698410589859,[4,5,0,8,9,2,3,1,6,7]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,8,9,2,3,1,6,7]) ∧ relabel (permFn 9 [4,5,0,8,9,2,3,1,6,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56404524410)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs86, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs87 : pairFamily 9 56404524473 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{4,8},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row87 : RegisteredMap (stage .c32) ⟨56404524473,1192094463611175315614417758961004067,[7,2,4,6,0,1,9,5,3,8]⟩ := by
  change Function.Bijective (permFn 9 [7,2,4,6,0,1,9,5,3,8]) ∧ relabel (permFn 9 [7,2,4,6,0,1,9,5,3,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56404524473)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs87, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
