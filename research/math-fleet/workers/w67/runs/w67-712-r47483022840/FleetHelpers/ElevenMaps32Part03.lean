import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs24 : pairFamily 9 33033870395 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row24 : RegisteredMap (stage .c32) ⟨33033870395,950814800120264502385234662842429027,[5,4,1,0,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [5,4,1,0,2,3,7,9,6,8]) ∧ relabel (permFn 9 [5,4,1,0,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33033870395)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs24, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs25 : pairFamily 9 33033870521 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row25 : RegisteredMap (stage .c32) ⟨33033870521,953410948549531915555485164293058147,[5,6,1,0,2,3,7,9,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,1,0,2,3,7,9,4,8]) ∧ relabel (permFn 9 [5,6,1,0,2,3,7,9,4,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33033870521)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs25, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs26 : pairFamily 9 33034853565 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c32) ⟨33034853565,953410948549531915555485164293058147,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,2,3,7,9,6,8]) ∧ relabel (permFn 9 [4,5,0,1,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33034853565)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs26, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs27 : pairFamily 9 33034854073 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row27 : RegisteredMap (stage .c32) ⟨33034854073,953410948549531915555485164293058147,[5,4,0,1,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [5,4,0,1,2,3,7,9,6,8]) ∧ relabel (permFn 9 [5,4,0,1,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33034854073)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs27, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs28 : pairFamily 9 33034854076 =
    {{0,3},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row28 : RegisteredMap (stage .c32) ⟨33034854076,950814800120264502385234662842429027,[5,6,0,1,2,3,7,9,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,0,1,2,3,7,9,4,8]) ∧ relabel (permFn 9 [5,6,0,1,2,3,7,9,4,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33034854076)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs28, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs29 : pairFamily 9 33034919870 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{0,8},{1,2},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row29 : RegisteredMap (stage .c32) ⟨33034919870,1192094463611175315614417758961004067,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,0,1,9,6,7,8]) ∧ relabel (permFn 9 [2,3,4,5,0,1,9,6,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33034919870)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs29, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs30 : pairFamily 9 33068392121 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row30 : RegisteredMap (stage .c32) ⟨33068392121,950814800120264502385234662842429027,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,2,3,7,9,6,8]) ∧ relabel (permFn 9 [4,5,0,1,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33068392121)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs30, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs31 : pairFamily 9 33068407869 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row31 : RegisteredMap (stage .c32) ⟨33068407869,950814800120264502385234662842429027,[5,4,0,1,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [5,4,0,1,2,3,7,9,6,8]) ∧ relabel (permFn 9 [5,4,0,1,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33068407869)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs31, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
