import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check25
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 45415365817 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c25) ⟨45415365817,1134817047832511009097060776503144035,[1,0,2,3,4,5,6,8,9,7]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,8,9,7]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,8,9,7]) (extend
    (family 9 16295349531857100853933859) (pairFamily 9 45415365817)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_16295349531857100853933859, pairs0, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs1 : pairFamily 9 48703698089 =
    {{0,1},{0,4},{0,6},{0,8},{1,4},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c25) ⟨48703698089,1228533753233421830776333199022485155,[9,3,5,6,0,8,1,2,7,4]⟩ := by
  change Function.Bijective (permFn 9 [9,3,5,6,0,8,1,2,7,4]) ∧ relabel (permFn 9 [9,3,5,6,0,8,1,2,7,4]) (extend
    (family 9 16295349531857100853933859) (pairFamily 9 48703698089)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_16295349531857100853933859, pairs1, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

private theorem pairs2 : pairFamily 9 55213255833 =
    {{0,1},{0,4},{0,5},{0,8},{1,4},{1,5},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c25) ⟨55213255833,1228533753233421830776333199022485155,[9,3,5,6,0,1,8,2,7,4]⟩ := by
  change Function.Bijective (permFn 9 [9,3,5,6,0,1,8,2,7,4]) ∧ relabel (permFn 9 [9,3,5,6,0,1,8,2,7,4]) (extend
    (family 9 16295349531857100853933859) (pairFamily 9 55213255833)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_16295349531857100853933859, pairs2, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check25
