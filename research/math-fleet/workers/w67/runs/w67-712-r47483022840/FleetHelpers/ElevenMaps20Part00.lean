import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check20
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 66889145529 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c20) ⟨66889145529,1192084322406373494543728335819353763,[0,1,2,7,6,4,5,9,8,3]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,7,6,4,5,9,8,3]) ∧ relabel (permFn 9 [0,1,2,7,6,4,5,9,8,3]) (extend
    (family 9 3601486481648209374410531) (pairFamily 9 66889145529)) =
    family 10 1192084322406373494543728335819353763
  rw [Literals.family_9_3601486481648209374410531, pairs0, Literals.family_10_1192084322406373494543728335819353763]
  decide +kernel

private theorem pairs1 : pairFamily 9 66889243835 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c20) ⟨66889243835,1228533753233421830776333199022485155,[0,7,5,8,4,9,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [0,7,5,8,4,9,2,1,3,6]) ∧ relabel (permFn 9 [0,7,5,8,4,9,2,1,3,6]) (extend
    (family 9 3601486481648209374410531) (pairFamily 9 66889243835)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_3601486481648209374410531, pairs1, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

private theorem pairs2 : pairFamily 9 66889244089 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c20) ⟨66889244089,1228533753233421830776333199022485155,[7,0,5,8,4,9,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [7,0,5,8,4,9,2,1,3,6]) ∧ relabel (permFn 9 [7,0,5,8,4,9,2,1,3,6]) (extend
    (family 9 3601486481648209374410531) (pairFamily 9 66889244089)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_3601486481648209374410531, pairs2, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

private theorem pairs3 : pairFamily 9 66889244090 =
    {{0,2},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c20) ⟨66889244090,1192563489072005443947296628425862819,[8,5,2,4,7,0,9,6,1,3]⟩ := by
  change Function.Bijective (permFn 9 [8,5,2,4,7,0,9,6,1,3]) ∧ relabel (permFn 9 [8,5,2,4,7,0,9,6,1,3]) (extend
    (family 9 3601486481648209374410531) (pairFamily 9 66889244090)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_3601486481648209374410531, pairs3, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check20
