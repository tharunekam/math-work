import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check13
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 34039358406 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c13) ⟨34039358406,1192094463611175315614417776173362851,[4,6,0,1,7,2,3,8,9,5]⟩ := by
  change Function.Bijective (permFn 9 [4,6,0,1,7,2,3,8,9,5]) ∧ relabel (permFn 9 [4,6,0,1,7,2,3,8,9,5]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 34039358406)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_15309555393735663058483043, pairs0, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs1 : pairFamily 9 34040406854 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{4,5},{4,6},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c13) ⟨34040406854,1192084322406373489779205803084590755,[4,6,0,1,7,2,3,8,9,5]⟩ := by
  change Function.Bijective (permFn 9 [4,6,0,1,7,2,3,8,9,5]) ∧ relabel (permFn 9 [4,6,0,1,7,2,3,8,9,5]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 34040406854)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_15309555393735663058483043, pairs1, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs2 : pairFamily 9 34040406980 =
    {{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{4,5},{4,6},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c13) ⟨34040406980,1192084322406373489779205803084590755,[4,6,9,1,7,2,3,8,0,5]⟩ := by
  change Function.Bijective (permFn 9 [4,6,9,1,7,2,3,8,0,5]) ∧ relabel (permFn 9 [4,6,9,1,7,2,3,8,0,5]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 34040406980)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_15309555393735663058483043, pairs2, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs3 : pairFamily 9 57408374734 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,8},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c13) ⟨57408374734,1228533753233421830776333199022485155,[0,1,9,3,4,5,6,7,2,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,9,3,4,5,6,7,2,8]) ∧ relabel (permFn 9 [0,1,9,3,4,5,6,7,2,8]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 57408374734)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_15309555393735663058483043, pairs3, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

private theorem pairs4 : pairFamily 9 57429379022 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,8},{2,3},{2,5},{2,6},{2,7},{3,7},{3,8},{4,5},{4,6},{4,7},{5,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c13) ⟨57429379022,1137714896472488201550907692859780707,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 57429379022)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_15309555393735663058483043, pairs4, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs5 : pairFamily 9 57678971846 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,8},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{4,8},{5,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c13) ⟨57678971846,1134817047832511009097060776503144035,[4,5,1,0,7,2,3,9,8,6]⟩ := by
  change Function.Bijective (permFn 9 [4,5,1,0,7,2,3,9,8,6]) ∧ relabel (permFn 9 [4,5,1,0,7,2,3,9,8,6]) (extend
    (family 9 15309555393735663058483043) (pairFamily 9 57678971846)) =
    family 10 1134817047832511009097060776503144035
  rw [Literals.family_9_15309555393735663058483043, pairs5, Literals.family_10_1134817047832511009097060776503144035]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check13
