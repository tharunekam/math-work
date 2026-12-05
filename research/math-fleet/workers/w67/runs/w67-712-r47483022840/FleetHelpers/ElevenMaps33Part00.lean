import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check33
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 805263601 =
    {{0,1},{0,5},{0,6},{0,7},{0,8},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c33) ⟨805263601,620640402966432866142467703215994579,[0,9,4,7,5,3,6,8,2,1]⟩ := by
  change Function.Bijective (permFn 9 [0,9,4,7,5,3,6,8,2,1]) ∧ relabel (permFn 9 [0,9,4,7,5,3,6,8,2,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 805263601)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs0, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs1 : pairFamily 9 805271729 =
    {{0,1},{0,5},{0,6},{0,8},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c33) ⟨805271729,620640402966432866142467703215994579,[9,0,4,7,5,3,6,8,2,1]⟩ := by
  change Function.Bijective (permFn 9 [9,0,4,7,5,3,6,8,2,1]) ∧ relabel (permFn 9 [9,0,4,7,5,3,6,8,2,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 805271729)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs1, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs2 : pairFamily 9 805271792 =
    {{0,5},{0,6},{0,7},{0,8},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c33) ⟨805271792,379684804002593477574767512307625507,[5,6,0,1,7,2,3,9,4,8]⟩ := by
  change Function.Bijective (permFn 9 [5,6,0,1,7,2,3,9,4,8]) ∧ relabel (permFn 9 [5,6,0,1,7,2,3,9,4,8]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 805271792)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_3607389430744597176186659, pairs2, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

private theorem pairs3 : pairFamily 9 2145265486 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c33) ⟨2145265486,947339015746503470837558567911550627,[2,9,0,7,1,8,4,3,5,6]⟩ := by
  change Function.Bijective (permFn 9 [2,9,0,7,1,8,4,3,5,6]) ∧ relabel (permFn 9 [2,9,0,7,1,8,4,3,5,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 2145265486)) =
    family 10 947339015746503470837558567911550627
  rw [Literals.family_9_3607389430744597176186659, pairs3, Literals.family_10_947339015746503470837558567911550627]
  decide +kernel

private theorem pairs4 : pairFamily 9 5868775374 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c33) ⟨5868775374,620640402966432866142467703215994579,[4,7,3,6,2,0,9,5,8,1]⟩ := by
  change Function.Bijective (permFn 9 [4,7,3,6,2,0,9,5,8,1]) ∧ relabel (permFn 9 [4,7,3,6,2,0,9,5,8,1]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 5868775374)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_3607389430744597176186659, pairs4, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs5 : pairFamily 9 6360444766 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,6},{2,7},{2,8},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c33) ⟨6360444766,1137714896472488201550907692859780707,[8,2,0,7,1,9,5,3,4,6]⟩ := by
  change Function.Bijective (permFn 9 [8,2,0,7,1,9,5,3,4,6]) ∧ relabel (permFn 9 [8,2,0,7,1,9,5,3,4,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 6360444766)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs5, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs6 : pairFamily 9 6368571230 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,8}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c33) ⟨6368571230,1137714896472488201550907692859780707,[8,2,7,0,1,9,5,3,4,6]⟩ := by
  change Function.Bijective (permFn 9 [8,2,7,0,1,9,5,3,4,6]) ∧ relabel (permFn 9 [8,2,7,0,1,9,5,3,4,6]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 6368571230)) =
    family 10 1137714896472488201550907692859780707
  rw [Literals.family_9_3607389430744597176186659, pairs6, Literals.family_10_1137714896472488201550907692859780707]
  decide +kernel

private theorem pairs7 : pairFamily 9 6368800606 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,6},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,8}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c33) ⟨6368800606,855104802653499003692692999949233827,[2,3,5,6,8,1,0,4,9,7]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,8,1,0,4,9,7]) ∧ relabel (permFn 9 [2,3,5,6,8,1,0,4,9,7]) (extend
    (family 9 3607389430744597176186659) (pairFamily 9 6368800606)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430744597176186659, pairs7, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check33
