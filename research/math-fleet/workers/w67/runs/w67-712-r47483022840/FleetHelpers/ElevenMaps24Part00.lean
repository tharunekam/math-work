import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check24
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 45415365817 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c24) ⟨45415365817,1134817047213541579750180997759233635,[1,0,2,3,4,5,6,8,9,7]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,8,9,7]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,8,9,7]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 45415365817)) =
    family 10 1134817047213541579750180997759233635
  rw [Literals.family_9_16295201966911710432261923, pairs0, Literals.family_10_1134817047213541579750180997759233635]
  decide +kernel

private theorem pairs1 : pairFamily 9 45951188153 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{3,8},{4,7},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c24) ⟨45951188153,1134817047832511009097060776503144035,[1,0,2,7,4,5,6,8,9,3]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,7,4,5,6,8,9,3]) ∧ relabel (permFn 9 [1,0,2,7,4,5,6,8,9,3]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 45951188153)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_16295201966911710432261923, pairs1, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs2 : pairFamily 9 45951286459 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{3,8},{4,7},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c24) ⟨45951286459,947339015746503470837558567911550627,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 45951286459)) =
    family 10 947339015746503470837558567911550627
  rw [Literals.family_9_16295201966911710432261923, pairs2, Literals.family_10_947339015746503470837558567911550627]
  decide +kernel

private theorem pairs3 : pairFamily 9 45952171193 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c24) ⟨45952171193,1134817047832511009097060776503144035,[1,0,2,7,9,5,6,8,4,3]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,7,9,5,6,8,4,3]) ∧ relabel (permFn 9 [1,0,2,7,9,5,6,8,4,3]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 45952171193)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_16295201966911710432261923, pairs3, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs4 : pairFamily 9 48703698089 =
    {{0,1},{0,4},{0,6},{0,8},{1,4},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,7},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c24) ⟨48703698089,1192563489072005443947296628425862819,[0,1,2,3,8,4,6,9,5,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,8,4,6,9,5,7]) ∧ relabel (permFn 9 [0,1,2,3,8,4,6,9,5,7]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 48703698089)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_16295201966911710432261923, pairs4, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

private theorem pairs5 : pairFamily 9 55213255833 =
    {{0,1},{0,4},{0,5},{0,8},{1,4},{1,5},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c24) ⟨55213255833,1192563489072005443947296628425862819,[0,1,2,3,8,6,4,9,5,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,8,6,4,9,5,7]) ∧ relabel (permFn 9 [0,1,2,3,8,6,4,9,5,7]) (extend
    (family 9 16295201966911710432261923) (pairFamily 9 55213255833)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_16295201966911710432261923, pairs5, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check24
