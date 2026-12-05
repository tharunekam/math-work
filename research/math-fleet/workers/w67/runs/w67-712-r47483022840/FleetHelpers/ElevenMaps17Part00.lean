import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check17
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 19325134670 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c17) ⟨19325134670,1137714896472488201550907692859780707,[8,2,0,7,1,5,9,3,6,4]⟩ := by
  change Function.Bijective (permFn 9 [8,2,0,7,1,5,9,3,6,4]) ∧ relabel (permFn 9 [8,2,0,7,1,5,9,3,6,4]) (extend
    (family 9 3299250415199271208810275) (pairFamily 9 19325134670)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3299250415199271208810275, pairs0, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs1 : pairFamily 9 64136554318 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c17) ⟨64136554318,1192094463611175315614417776173362851,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,8,0,1,6,9,7]) ∧ relabel (permFn 9 [2,3,4,5,8,0,1,6,9,7]) (extend
    (family 9 3299250415199271208810275) (pairFamily 9 64136554318)) =
    family 10 1192094463611175315614417776173362851
  rw [Literals.family_9_3299250415199271208810275, pairs1, Literals.family_10_1192094463611175315614417776173362851]
  decide +kernel

private theorem pairs2 : pairFamily 9 64138715974 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c17) ⟨64138715974,1228997713662599815307684696289963683,[4,5,0,1,7,2,3,8,9,6]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,7,2,3,8,9,6]) ∧ relabel (permFn 9 [4,5,0,1,7,2,3,8,9,6]) (extend
    (family 9 3299250415199271208810275) (pairFamily 9 64138715974)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_3299250415199271208810275, pairs2, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs3 : pairFamily 9 64138716049 =
    {{0,1},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c17) ⟨64138716049,1192563489072005443947296628425862819,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 3299250415199271208810275) (pairFamily 9 64138716049)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_3299250415199271208810275, pairs3, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

private theorem pairs4 : pairFamily 9 64138725447 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c17) ⟨64138725447,1192563489072005443947296628425862819,[1,0,2,3,4,8,6,7,5,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,8,6,7,5,9]) ∧ relabel (permFn 9 [1,0,2,3,4,8,6,7,5,9]) (extend
    (family 9 3299250415199271208810275) (pairFamily 9 64138725447)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_3299250415199271208810275, pairs4, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check17
