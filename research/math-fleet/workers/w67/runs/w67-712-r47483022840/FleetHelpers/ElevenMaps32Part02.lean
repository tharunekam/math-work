import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs16 : pairFamily 9 32697181126 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row16 : RegisteredMap (stage .c32) ⟨32697181126,950814800120264502385234662842429027,[0,9,2,3,4,5,6,7,1,8]⟩ := by
  change Function.Bijective (permFn 9 [0,9,2,3,4,5,6,7,1,8]) ∧ relabel (permFn 9 [0,9,2,3,4,5,6,7,1,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 32697181126)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs16, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs17 : pairFamily 9 33032723641 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c32) ⟨33032723641,658007160032504233432924976419942051,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032723641)) =
    family 10 658007160032504233432924976419942051
  rw [Literals.family_9_17916298368533164046874403, pairs17, Literals.family_10_658007160032504233432924976419942051]
  decide +kernel

private theorem pairs18 : pairFamily 9 33032723655 =
    {{0,1},{0,2},{0,3},{0,7},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row18 : RegisteredMap (stage .c32) ⟨33032723655,1228997713655666791015021698410589859,[8,0,2,3,4,5,6,9,1,7]⟩ := by
  change Function.Bijective (permFn 9 [8,0,2,3,4,5,6,9,1,7]) ∧ relabel (permFn 9 [8,0,2,3,4,5,6,9,1,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032723655)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs18, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs19 : pairFamily 9 33032725433 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row19 : RegisteredMap (stage .c32) ⟨33032725433,1228997713655666791015021698410589859,[0,8,2,3,4,5,6,9,1,7]⟩ := by
  change Function.Bijective (permFn 9 [0,8,2,3,4,5,6,9,1,7]) ∧ relabel (permFn 9 [0,8,2,3,4,5,6,9,1,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032725433)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs19, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs20 : pairFamily 9 33032821947 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row20 : RegisteredMap (stage .c32) ⟨33032821947,953410948549531915555485164293058147,[4,5,1,0,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,1,0,2,3,7,9,6,8]) ∧ relabel (permFn 9 [4,5,1,0,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032821947)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs20, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs21 : pairFamily 9 33032822201 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row21 : RegisteredMap (stage .c32) ⟨33032822201,953410948549531915555485164293058147,[5,4,1,0,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [5,4,1,0,2,3,7,9,6,8]) ∧ relabel (permFn 9 [5,4,1,0,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032822201)) =
    family 10 953410948549531915555485164293058147
  rw [Literals.family_9_17916298368533164046874403, pairs21, Literals.family_10_953410948549531915555485164293058147]
  decide +kernel

private theorem pairs22 : pairFamily 9 33032822202 =
    {{0,2},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c32) ⟨33032822202,950814800120264502385234662842429027,[5,6,1,0,2,3,7,9,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,1,0,2,3,7,9,4,8]) ∧ relabel (permFn 9 [5,6,1,0,2,3,7,9,4,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33032822202)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs22, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs23 : pairFamily 9 33033854393 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{2,3},{2,7},{2,8},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row23 : RegisteredMap (stage .c32) ⟨33033854393,950814800120264502385234662842429027,[4,5,1,0,2,3,7,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,1,0,2,3,7,9,6,8]) ∧ relabel (permFn 9 [4,5,1,0,2,3,7,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 33033854393)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs23, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
