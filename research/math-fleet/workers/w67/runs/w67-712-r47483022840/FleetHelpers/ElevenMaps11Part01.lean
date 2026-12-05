import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08

namespace FleetHelpers.ElevenBroadCases.Check11
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 9 55282234214 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{1,7},{1,8},{2,3},{2,4},{2,5},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c11) ⟨55282234214,1192094463611175315614417776173362851,[1,0,2,7,4,5,6,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,7,4,5,6,3,9,8]) ∧ relabel (permFn 9 [1,0,2,7,4,5,6,3,9,8]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 55282234214)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_17916298368255803648833379, pairs8, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs9 : pairFamily 9 56087935862 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,3},{2,4},{2,7},{2,8},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c11) ⟨56087935862,1134817047213541579750180997759233635,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56087935862)) =
    family 10 1134817047213541579750180997759233635
  rw [Literals.family_9_17916298368255803648833379, pairs9, Literals.family_10_1134817047213541579750180997759233635]
  decide +kernel

private theorem pairs10 : pairFamily 9 56089967478 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{2,8},{3,4},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c11) ⟨56089967478,1134817047213541579750180997759233635,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,3,2,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,3,2,4,5,6,7,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56089967478)) =
    family 10 1134817047213541579750180997759233635
  rw [Literals.family_9_17916298368255803648833379, pairs10, Literals.family_10_1134817047213541579750180997759233635]
  decide +kernel

private theorem pairs11 : pairFamily 9 56090000246 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,4},{2,7},{2,8},{3,4},{3,7},{3,8},{4,5},{4,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c11) ⟨56090000246,1134817047832511009097060776503144035,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56090000246)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_17916298368255803648833379, pairs11, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs12 : pairFamily 9 56341625718 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{2,8},{3,4},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c11) ⟨56341625718,1134817047832511009097060776503144035,[0,1,7,2,4,5,6,3,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,7,2,4,5,6,3,8,9]) ∧ relabel (permFn 9 [0,1,7,2,4,5,6,3,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56341625718)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_17916298368255803648833379, pairs12, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs13 : pairFamily 9 56355847030 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,3},{2,4},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c11) ⟨56355847030,1134817047832511009097060776503144035,[0,1,2,7,4,5,6,3,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,7,4,5,6,3,8,9]) ∧ relabel (permFn 9 [0,1,2,7,4,5,6,3,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56355847030)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_17916298368255803648833379, pairs13, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

private theorem pairs14 : pairFamily 9 56356305782 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{2,8},{3,7},{3,8},{4,5},{4,6},{4,7},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c11) ⟨56356305782,1134817047213541579750180997759233635,[0,1,3,7,4,5,6,2,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,3,7,4,5,6,2,8,9]) ∧ relabel (permFn 9 [0,1,3,7,4,5,6,2,8,9]) (extend
    (family 9 17916298368255803648833379) (pairFamily 9 56356305782)) =
    family 10 1134817047213541579750180997759233635
  rw [Literals.family_9_17916298368255803648833379, pairs14, Literals.family_10_1134817047213541579750180997759233635]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check11
