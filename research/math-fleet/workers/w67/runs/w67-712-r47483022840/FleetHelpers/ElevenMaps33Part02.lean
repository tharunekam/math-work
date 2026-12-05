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

private theorem pairs16 : pairFamily 9 45885105073 =
    {{0,1},{0,5},{0,6},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row16 : RegisteredMap (stage .c33) ⟨45885105073,855104802653499003692692999949233827,[0,1,2,3,4,5,6,9,8,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,9,8,7]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,9,8,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 45885105073)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs16, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs17 : pairFamily 9 45885118535 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c33) ⟨45885118535,855104802653499003692692999949233827,[1,0,2,3,4,5,6,9,8,7]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,9,8,7]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,9,8,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 45885118535)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs17, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs18 : pairFamily 9 45885118641 =
    {{0,1},{0,5},{0,6},{0,8},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row18 : RegisteredMap (stage .c33) ⟨45885118641,947339015746503470837558567911550627,[4,8,2,9,3,0,7,5,1,6]⟩ := by
  change Function.Bijective (permFn 9 [4,8,2,9,3,0,7,5,1,6]) ∧ relabel (permFn 9 [4,8,2,9,3,0,7,5,1,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 45885118641)) =
    family 10 947339015746503470837558567911550627
  rw [Literals.family_9_3607389430744597176186659, pairs18, Literals.family_10_947339015746503470837558567911550627]
  decide +kernel

private theorem pairs19 : pairFamily 9 46956685134 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row19 : RegisteredMap (stage .c33) ⟨46956685134,1192084322406373494543728335819353763,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,8,0,1,6,9,7]) ∧ relabel (permFn 9 [2,3,4,5,8,0,1,6,9,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46956685134)) =
    family 10 1192084322406373494543728335819353763
  rw [Literals.family_9_3607389430744597176186659, pairs19, Literals.family_10_1192084322406373494543728335819353763]
  decide +kernel

private theorem pairs20 : pairFamily 9 46958846790 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row20 : RegisteredMap (stage .c33) ⟨46958846790,1228997940824597024175251013303528995,[4,5,0,1,7,2,3,8,9,6]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,7,2,3,8,9,6]) ∧ relabel (permFn 9 [4,5,0,1,7,2,3,8,9,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46958846790)) =
    family 10 1228997940824597024175251013303528995
  rw [Literals.family_9_3607389430744597176186659, pairs20, Literals.family_10_1228997940824597024175251013303528995]
  decide +kernel

private theorem pairs21 : pairFamily 9 46958846865 =
    {{0,1},{0,5},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row21 : RegisteredMap (stage .c33) ⟨46958846865,1137714896472488201550907692859780707,[5,9,8,2,3,0,7,4,1,6]⟩ := by
  change Function.Bijective (permFn 9 [5,9,8,2,3,0,7,4,1,6]) ∧ relabel (permFn 9 [5,9,8,2,3,0,7,4,1,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46958846865)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs21, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs22 : pairFamily 9 46958846881 =
    {{0,1},{0,6},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c33) ⟨46958846881,1137714896472488201550907692859780707,[5,9,8,2,3,7,0,4,1,6]⟩ := by
  change Function.Bijective (permFn 9 [5,9,8,2,3,7,0,4,1,6]) ∧ relabel (permFn 9 [5,9,8,2,3,7,0,4,1,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46958846881)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs22, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs23 : pairFamily 9 46958856263 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row23 : RegisteredMap (stage .c33) ⟨46958856263,1137714896472488201550907692859780707,[9,5,8,2,3,0,7,4,1,6]⟩ := by
  change Function.Bijective (permFn 9 [9,5,8,2,3,0,7,4,1,6]) ∧ relabel (permFn 9 [9,5,8,2,3,0,7,4,1,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46958856263)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs23, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
