import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs48 : pairFamily 9 46623302553 =
    {{0,1},{0,4},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row48 : RegisteredMap (stage .c32) ⟨46623302553,950814800120264502385234662842429027,[1,0,2,3,5,6,4,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,5,6,4,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,5,6,4,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46623302553)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs48, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs49 : pairFamily 9 46623312967 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row49 : RegisteredMap (stage .c32) ⟨46623312967,950814800120264502385234662842429027,[0,1,2,3,5,6,4,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,5,6,4,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,5,6,4,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46623312967)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs49, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs50 : pairFamily 9 46623313049 =
    {{0,1},{0,4},{0,5},{0,8},{1,4},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row50 : RegisteredMap (stage .c32) ⟨46623313049,1192094463611175315614417758961004067,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,2,3,7,9,6,8]) ∧ relabel (permFn 9 [4,5,0,1,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46623313049)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs50, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs51 : pairFamily 9 46690411334 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row51 : RegisteredMap (stage .c32) ⟨46690411334,658007160032504233432924976419942051,[9,2,4,5,0,1,8,6,3,7]⟩ := by
  change Function.Bijective (permFn 9 [9,2,4,5,0,1,8,6,3,7]) ∧ relabel (permFn 9 [9,2,4,5,0,1,8,6,3,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690411334)) =
    family 10 658007160032504233432924976419942051
  rw [Literals.family_9_17916298368533164046874403, pairs51, Literals.family_10_658007160032504233432924976419942051]
  decide +kernel

private theorem pairs52 : pairFamily 9 46690411401 =
    {{0,1},{0,4},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row52 : RegisteredMap (stage .c32) ⟨46690411401,953410948549531915555485164293058147,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690411401)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs52, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs53 : pairFamily 9 46690411409 =
    {{0,1},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row53 : RegisteredMap (stage .c32) ⟨46690411409,953410948549531915555485164293058147,[1,0,2,3,5,4,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,5,4,6,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,5,4,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690411409)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs53, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs54 : pairFamily 9 46690411425 =
    {{0,1},{0,6},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row54 : RegisteredMap (stage .c32) ⟨46690411425,953410948549531915555485164293058147,[1,0,2,3,5,6,4,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,5,6,4,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,5,6,4,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690411425)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs54, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs55 : pairFamily 9 46690419783 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row55 : RegisteredMap (stage .c32) ⟨46690419783,953410948549531915555485164293058147,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46690419783)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs55, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
