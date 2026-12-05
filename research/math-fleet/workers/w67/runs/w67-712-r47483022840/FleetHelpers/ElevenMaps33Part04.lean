import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs32 : pairFamily 9 66857721021 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row32 : RegisteredMap (stage .c33) ⟨66857721021,1137714896472488201550907692859780707,[0,7,9,5,4,8,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [0,7,9,5,4,8,2,1,3,6]) ∧ relabel (permFn 9 [0,7,9,5,4,8,2,1,3,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66857721021)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs32, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs33 : pairFamily 9 66857721529 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row33 : RegisteredMap (stage .c33) ⟨66857721529,1137714896472488201550907692859780707,[7,0,9,5,4,8,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [7,0,9,5,4,8,2,1,3,6]) ∧ relabel (permFn 9 [7,0,9,5,4,8,2,1,3,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66857721529)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs33, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs34 : pairFamily 9 66857721532 =
    {{0,3},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row34 : RegisteredMap (stage .c33) ⟨66857721532,855104802653499003692692999949233827,[5,6,1,0,9,2,3,8,4,7]⟩ := by
  change Function.Bijective (permFn 9 [5,6,1,0,9,2,3,8,4,7]) ∧ relabel (permFn 9 [5,6,1,0,9,2,3,8,4,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66857721532)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs34, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs35 : pairFamily 9 66857787326 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{0,8},{1,2},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,7},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row35 : RegisteredMap (stage .c33) ⟨66857787326,947339015746503470837558567911550627,[0,7,4,8,5,9,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [0,7,4,8,5,9,2,1,3,6]) ∧ relabel (permFn 9 [0,7,4,8,5,9,2,1,3,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66857787326)) =
    family 10 947339015746503470837558567911550627
  rw [Literals.family_9_3607389430744597176186659, pairs35, Literals.family_10_947339015746503470837558567911550627]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
