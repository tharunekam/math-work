import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check26
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 45886331894 =
    {{0,2},{0,3},{0,5},{0,6},{0,7},{0,8},{1,2},{1,3},{1,5},{1,6},{1,8},{2,3},{2,4},{2,7},{3,7},{3,8},{4,5},{4,6},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c26) ⟨45886331894,947339015746503470837558567911550627,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,9,8]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 45886331894)) =
    family 10 947339015746503470837558567911550627
  rw [Literals.family_9_16518481213350292192294755, pairs0, Literals.family_10_947339015746503470837558567911550627]
  decide +kernel

private theorem pairs1 : pairFamily 9 49080390630 =
    {{0,2},{0,3},{0,6},{0,7},{0,8},{1,2},{1,3},{1,6},{1,8},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{4,8},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c26) ⟨49080390630,1192563489072005443947296628425862819,[8,6,0,1,2,3,7,5,9,4]⟩ := by
  change Function.Bijective (permFn 9 [8,6,0,1,2,3,7,5,9,4]) ∧ relabel (permFn 9 [8,6,0,1,2,3,7,5,9,4]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 49080390630)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_16518481213350292192294755, pairs1, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

private theorem pairs2 : pairFamily 9 49107686374 =
    {{0,2},{0,3},{0,6},{0,7},{0,8},{1,2},{1,3},{1,6},{1,8},{2,3},{2,4},{2,5},{2,7},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{5,8},{6,7},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c26) ⟨49107686374,855104802653499003692692999949233827,[5,8,2,4,0,7,9,6,3,1]⟩ := by
  change Function.Bijective (permFn 9 [5,8,2,4,0,7,9,6,3,1]) ∧ relabel (permFn 9 [5,8,2,4,0,7,9,6,3,1]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 49107686374)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_16518481213350292192294755, pairs2, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs3 : pairFamily 9 55527164886 =
    {{0,2},{0,3},{0,5},{0,7},{0,8},{1,2},{1,3},{1,5},{1,8},{2,4},{2,6},{2,7},{3,4},{3,6},{3,7},{4,5},{4,6},{4,8},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c26) ⟨55527164886,1192563489072005443947296628425862819,[8,6,0,1,2,7,3,5,9,4]⟩ := by
  change Function.Bijective (permFn 9 [8,6,0,1,2,7,3,5,9,4]) ∧ relabel (permFn 9 [8,6,0,1,2,7,3,5,9,4]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 55527164886)) =
    family 10 1192563489072005443947296628425862819
  rw [Literals.family_9_16518481213350292192294755, pairs3, Literals.family_10_1192563489072005443947296628425862819]
  decide +kernel

private theorem pairs4 : pairFamily 9 55550266326 =
    {{0,2},{0,3},{0,5},{0,7},{0,8},{1,2},{1,3},{1,5},{1,8},{2,3},{2,4},{2,6},{2,7},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c26) ⟨55550266326,855104802653499003692692999949233827,[5,8,2,4,0,9,7,6,3,1]⟩ := by
  change Function.Bijective (permFn 9 [5,8,2,4,0,9,7,6,3,1]) ∧ relabel (permFn 9 [5,8,2,4,0,9,7,6,3,1]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 55550266326)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_16518481213350292192294755, pairs4, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs5 : pairFamily 9 57678971846 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,8},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{4,8},{5,6},{5,8},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c26) ⟨57678971846,1134817047213541579750180997759233635,[4,5,1,0,2,3,7,9,8,6]⟩ := by
  change Function.Bijective (permFn 9 [4,5,1,0,2,3,7,9,8,6]) ∧ relabel (permFn 9 [4,5,1,0,2,3,7,9,8,6]) (extend
    (family 9 16518481213350292192294755) (pairFamily 9 57678971846)) =
    family 10 1134817047213541579750180997759233635
  rw [Literals.family_9_16518481213350292192294755, pairs5, Literals.family_10_1134817047213541579750180997759233635]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check26
