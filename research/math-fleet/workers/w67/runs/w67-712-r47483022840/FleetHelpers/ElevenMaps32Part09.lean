import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs72 : pairFamily 9 55272059750 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,3},{2,7},{2,8},{3,4},{3,5},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row72 : RegisteredMap (stage .c32) ⟨55272059750,1192094463611175315614417758961004067,[0,1,7,2,4,5,6,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,7,2,4,5,6,3,9,8]) ∧ relabel (permFn 9 [0,1,7,2,4,5,6,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55272059750)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs72, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs73 : pairFamily 9 55282217830 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,3},{2,4},{2,5},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row73 : RegisteredMap (stage .c32) ⟨55282217830,1192094463611175315614417758961004067,[0,1,2,7,4,5,6,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,7,4,5,6,3,9,8]) ∧ relabel (permFn 9 [0,1,2,7,4,5,6,3,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55282217830)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs73, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs74 : pairFamily 9 55404181358 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,7},{2,8},{3,5},{3,8},{4,5},{4,8},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row74 : RegisteredMap (stage .c32) ⟨55404181358,950814800120264502385234662842429027,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,1,9,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,0,1,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55404181358)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs74, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs75 : pairFamily 9 55416371054 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,5},{2,8},{3,7},{3,8},{4,5},{4,8},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row75 : RegisteredMap (stage .c32) ⟨55416371054,950814800120264502385234662842429027,[2,3,5,4,0,1,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,0,1,9,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,0,1,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55416371054)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs75, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs76 : pairFamily 9 55416764270 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,7},{2,8},{3,7},{3,8},{4,5},{4,8},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row76 : RegisteredMap (stage .c32) ⟨55416764270,953410948549531915555485164293058147,[2,3,5,6,0,1,9,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,0,1,9,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,0,1,9,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 55416764270)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs76, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs77 : pairFamily 9 56087919478 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,3},{2,4},{2,7},{2,8},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row77 : RegisteredMap (stage .c32) ⟨56087919478,953410948549531915555485164293058147,[2,3,4,5,1,0,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,1,0,9,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,1,0,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56087919478)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs77, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs78 : pairFamily 9 56089951094 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,4},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row78 : RegisteredMap (stage .c32) ⟨56089951094,953410948549531915555485164293058147,[2,3,5,4,1,0,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,4,1,0,9,6,7,8]) ∧ relabel (permFn 9 [2,3,5,4,1,0,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56089951094)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs78, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs79 : pairFamily 9 56089983862 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{2,4},{2,7},{2,8},{3,4},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row79 : RegisteredMap (stage .c32) ⟨56089983862,950814800120264502385234662842429027,[2,3,5,6,1,0,9,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,1,0,9,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,1,0,9,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 56089983862)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs79, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
