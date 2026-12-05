import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 33264590 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c2) ⟨33264590,1189537791515338826774307,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 33264590)) =
    family 9 1189537791515338826774307
  rw [Literals.family_8_30738491954281379, pairs0, Literals.family_9_1189537791515338826774307]
  decide +kernel

private theorem pairs1 : pairFamily 8 49207782 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c2) ⟨49207782,17500582399887237343803171,[2,3,5,6,8,0,1,4,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,6,8,0,1,4,7]) ∧ relabel (permFn 8 [2,3,5,6,8,0,1,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 49207782)) =
    family 9 17500582399887237343803171
  rw [Literals.family_8_30738491954281379, pairs1, Literals.family_9_17500582399887237343803171]
  decide +kernel

private theorem pairs2 : pairFamily 8 49763798 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,4},{2,6},{2,7},{3,4},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c2) ⟨49763798,17500582399887237343803171,[2,3,5,6,8,1,0,4,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,6,8,1,0,4,7]) ∧ relabel (permFn 8 [2,3,5,6,8,1,0,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 49763798)) =
    family 9 17500582399887237343803171
  rw [Literals.family_8_30738491954281379, pairs2, Literals.family_9_17500582399887237343803171]
  decide +kernel

private theorem pairs3 : pairFamily 8 50041806 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c2) ⟨50041806,3002926520937282588833571,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 50041806)) =
    family 9 3002926520937282588833571
  rw [Literals.family_8_30738491954281379, pairs3, Literals.family_9_3002926520937282588833571]
  decide +kernel

private theorem pairs4 : pairFamily 8 50319814 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c2) ⟨50319814,2809452601659924991112995,[4,5,0,1,7,2,3,8,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,0,1,7,2,3,8,6]) ∧ relabel (permFn 8 [4,5,0,1,7,2,3,8,6]) (extend
    (family 8 30738491954281379) (pairFamily 8 50319814)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_30738491954281379, pairs4, Literals.family_9_2809452601659924991112995]
  decide +kernel

private theorem pairs5 : pairFamily 8 56802286 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,5},{2,7},{3,7},{4,5},{4,7},{5,6}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c2) ⟨56802286,3299250415199271208810275,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 56802286)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_30738491954281379, pairs5, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs6 : pairFamily 8 57293806 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,7},{3,5},{3,7},{4,5},{4,7},{5,6}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c2) ⟨57293806,3299250415199271208810275,[0,1,3,2,4,8,6,7,5]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,8,6,7,5]) ∧ relabel (permFn 8 [0,1,3,2,4,8,6,7,5]) (extend
    (family 8 30738491954281379) (pairFamily 8 57293806)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_30738491954281379, pairs6, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs7 : pairFamily 8 57318382 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,5},{2,7},{3,5},{3,7},{4,5},{4,7},{5,6}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c2) ⟨57318382,3607389430375303003174691,[2,3,5,6,8,0,1,4,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,6,8,0,1,4,7]) ∧ relabel (permFn 8 [2,3,5,6,8,0,1,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 57318382)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_30738491954281379, pairs7, Literals.family_9_3607389430375303003174691]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
