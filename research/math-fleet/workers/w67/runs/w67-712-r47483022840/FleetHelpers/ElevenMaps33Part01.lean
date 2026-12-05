import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 9 18753677262 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{6,8}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c33) ⟨18753677262,620640402966432866142467703215994579,[4,7,3,6,2,9,0,5,8,1]⟩ := by
  change Function.Bijective (permFn 9 [4,7,3,6,2,9,0,5,8,1]) ∧ relabel (permFn 9 [4,7,3,6,2,9,0,5,8,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 18753677262)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs8, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs9 : pairFamily 9 19178108782 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,5},{2,7},{2,8},{3,7},{3,8},{4,5},{4,7},{4,8},{5,6},{6,8}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c33) ⟨19178108782,1137714896472488201550907692859780707,[8,2,0,7,1,5,9,3,4,6]⟩ := by
  change Function.Bijective (permFn 9 [8,2,0,7,1,5,9,3,4,6]) ∧ relabel (permFn 9 [8,2,0,7,1,5,9,3,4,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 19178108782)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs9, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs10 : pairFamily 9 19182172014 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,3},{2,7},{2,8},{3,5},{3,7},{3,8},{4,5},{4,7},{4,8},{5,6},{6,8}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c33) ⟨19182172014,1137714896472488201550907692859780707,[8,2,7,0,1,5,9,3,4,6]⟩ := by
  change Function.Bijective (permFn 9 [8,2,7,0,1,5,9,3,4,6]) ∧ relabel (permFn 9 [8,2,7,0,1,5,9,3,4,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 19182172014)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs10, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs11 : pairFamily 9 19182270318 =
    {{0,2},{0,3},{0,4},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{1,7},{2,5},{2,7},{2,8},{3,5},{3,7},{3,8},{4,5},{4,7},{4,8},{5,6},{6,8}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c33) ⟨19182270318,855104802653499003692692999949233827,[2,3,5,6,8,0,1,4,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,8,0,1,4,9,7]) ∧ relabel (permFn 9 [2,3,5,6,8,0,1,4,9,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 19182270318)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs11, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs12 : pairFamily 9 21974902734 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,8},{6,8}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c33) ⟨21974902734,379684804002593477574767512307625507,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,9,8]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 21974902734)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_3607389430744597176186659, pairs12, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

private theorem pairs13 : pairFamily 9 22332096382 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,8},{6,8}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c33) ⟨22332096382,1228997940824597024175251013303528995,[0,1,2,3,9,4,5,7,8,6]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,9,4,5,7,8,6]) ∧ relabel (permFn 9 [0,1,2,3,9,4,5,7,8,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 22332096382)) =
    family 10 1228997940824597024175251013303528995
  rw [Literals.family_9_3607389430744597176186659, pairs13, Literals.family_10_1228997940824597024175251013303528995]
  decide +kernel

private theorem pairs14 : pairFamily 9 33069506366 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c33) ⟨33069506366,1192084322406373494543728335819353763,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,9,2,3,8,6,7]) ∧ relabel (permFn 9 [4,5,0,1,9,2,3,8,6,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 33069506366)) =
    family 10 1192084322406373494543728335819353763
  rw [Literals.family_9_3607389430744597176186659, pairs14, Literals.family_10_1192084322406373494543728335819353763]
  decide +kernel

private theorem pairs15 : pairFamily 9 45415357625 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row15 : RegisteredMap (stage .c33) ⟨45415357625,1192084322406373494543728335819353763,[0,1,2,3,6,4,5,9,8,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,6,4,5,9,8,7]) ∧ relabel (permFn 9 [0,1,2,3,6,4,5,9,8,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 45415357625)) =
    family 10 1192084322406373494543728335819353763
  rw [Literals.family_9_3607389430744597176186659, pairs15, Literals.family_10_1192084322406373494543728335819353763]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
