import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals04

namespace FleetHelpers.ElevenBroadCases.Check3
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 116868566 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{2,4},{2,6},{2,7},{3,4},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c3) ⟨116868566,3299250415199271208810275,[5,6,0,1,2,7,3,8,4]⟩ := by
  change Function.Bijective (permFn 8 [5,6,0,1,2,7,3,8,4]) ∧ relabel (permFn 8 [5,6,0,1,2,7,3,8,4]) (extend
    (family 8 66767238002621347) (pairFamily 8 116868566)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_66767238002621347, pairs0, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs1 : pairFamily 8 183421414 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c3) ⟨183421414,3299250415199271208810275,[5,6,0,1,2,3,7,8,4]⟩ := by
  change Function.Bijective (permFn 8 [5,6,0,1,2,3,7,8,4]) ∧ relabel (permFn 8 [5,6,0,1,2,3,7,8,4]) (extend
    (family 8 66767238002621347) (pairFamily 8 183421414)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_66767238002621347, pairs1, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs2 : pairFamily 8 216165878 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{2,3},{2,4},{2,7},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c3) ⟨216165878,16295201966911710432261923,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 66767238002621347) (pairFamily 8 216165878)) =
    family 9 16295201966911710432261923
  rw [Literals.family_8_66767238002621347, pairs2, Literals.family_9_16295201966911710432261923]
  decide +kernel

private theorem pairs3 : pairFamily 8 216411638 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{2,3},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c3) ⟨216411638,16295201966911710432261923,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 66767238002621347) (pairFamily 8 216411638)) =
    family 9 16295201966911710432261923
  rw [Literals.family_8_66767238002621347, pairs3, Literals.family_9_16295201966911710432261923]
  decide +kernel

private theorem pairs4 : pairFamily 8 216419830 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{2,4},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c3) ⟨216419830,16295349531857100853933859,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 66767238002621347) (pairFamily 8 216419830)) =
    family 9 16295349531857100853933859
  rw [Literals.family_8_66767238002621347, pairs4, Literals.family_9_16295349531857100853933859]
  decide +kernel

private theorem pairs5 : pairFamily 8 220061241 =
    {{0,1},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c3) ⟨220061241,17916298368255803648833379,[1,0,2,3,4,5,6,8,7]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,4,5,6,8,7]) ∧ relabel (permFn 8 [1,0,2,3,4,5,6,8,7]) (extend
    (family 8 66767238002621347) (pairFamily 8 220061241)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_66767238002621347, pairs5, Literals.family_9_17916298368255803648833379]
  decide +kernel

private theorem pairs6 : pairFamily 8 220085819 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c3) ⟨220085819,16518481213350292192294755,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 66767238002621347) (pairFamily 8 220085819)) =
    family 9 16518481213350292192294755
  rw [Literals.family_8_66767238002621347, pairs6, Literals.family_9_16518481213350292192294755]
  decide +kernel

private theorem pairs7 : pairFamily 8 220331581 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c3) ⟨220331581,16518481213350292192294755,[0,1,3,2,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,3,2,4,5,6,7,8]) (extend
    (family 8 66767238002621347) (pairFamily 8 220331581)) =
    family 9 16518481213350292192294755
  rw [Literals.family_8_66767238002621347, pairs7, Literals.family_9_16518481213350292192294755]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check3
