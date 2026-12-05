import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs24 : pairFamily 9 46958858311 =
    {{0,1},{0,2},{0,3},{0,7},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row24 : RegisteredMap (stage .c33) ⟨46958858311,1137714896472488201550907692859780707,[9,5,8,2,3,7,0,4,1,6]⟩ := by
  change Function.Bijective (permFn 9 [9,5,8,2,3,7,0,4,1,6]) ∧ relabel (permFn 9 [9,5,8,2,3,7,0,4,1,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 46958858311)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs24, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs25 : pairFamily 9 66790742966 =
    {{0,2},{0,3},{0,5},{0,6},{0,8},{1,2},{1,3},{1,5},{1,6},{1,8},{2,3},{2,4},{2,7},{3,7},{4,5},{4,6},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row25 : RegisteredMap (stage .c33) ⟨66790742966,620640402966432866142467703215994579,[3,6,0,9,8,4,7,2,5,1]⟩ := by
  change Function.Bijective (permFn 9 [3,6,0,9,8,4,7,2,5,1]) ∧ relabel (permFn 9 [3,6,0,9,8,4,7,2,5,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66790742966)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs25, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs26 : pairFamily 9 66792774582 =
    {{0,2},{0,3},{0,5},{0,6},{0,8},{1,2},{1,3},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c33) ⟨66792774582,620640402966432866142467703215994579,[3,6,9,0,8,4,7,2,5,1]⟩ := by
  change Function.Bijective (permFn 9 [3,6,9,0,8,4,7,2,5,1]) ∧ relabel (permFn 9 [3,6,9,0,8,4,7,2,5,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66792774582)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs26, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs27 : pairFamily 9 66792807350 =
    {{0,2},{0,3},{0,5},{0,6},{0,8},{1,2},{1,3},{1,5},{1,6},{1,8},{2,4},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row27 : RegisteredMap (stage .c33) ⟨66792807350,379684804002593477574767512307625507,[2,3,5,6,9,0,1,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,9,0,1,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,9,0,1,4,7,8]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66792807350)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_3607389430744597176186659, pairs27, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

private theorem pairs28 : pairFamily 9 66855591097 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row28 : RegisteredMap (stage .c33) ⟨66855591097,1228997940824597024175251013303528995,[2,3,4,5,8,0,1,9,7,6]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,8,0,1,9,7,6]) ∧ relabel (permFn 9 [2,3,4,5,8,0,1,9,7,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66855591097)) =
    family 10 1228997940824597024175251013303528995
  rw [Literals.family_9_3607389430744597176186659, pairs28, Literals.family_10_1228997940824597024175251013303528995]
  decide +kernel

private theorem pairs29 : pairFamily 9 66855689403 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row29 : RegisteredMap (stage .c33) ⟨66855689403,1137714896472488201550907692859780707,[0,7,5,9,4,8,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [0,7,5,9,4,8,2,1,3,6]) ∧ relabel (permFn 9 [0,7,5,9,4,8,2,1,3,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66855689403)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs29, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs30 : pairFamily 9 66855689657 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row30 : RegisteredMap (stage .c33) ⟨66855689657,1137714896472488201550907692859780707,[7,0,5,9,4,8,2,1,3,6]⟩ := by
  change Function.Bijective (permFn 9 [7,0,5,9,4,8,2,1,3,6]) ∧ relabel (permFn 9 [7,0,5,9,4,8,2,1,3,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66855689657)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs30, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs31 : pairFamily 9 66855689658 =
    {{0,2},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row31 : RegisteredMap (stage .c33) ⟨66855689658,855104802653499003692692999949233827,[5,6,0,1,9,2,3,8,4,7]⟩ := by
  change Function.Bijective (permFn 9 [5,6,0,1,9,2,3,8,4,7]) ∧ relabel (permFn 9 [5,6,0,1,9,2,3,8,4,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 66855689658)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs31, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
