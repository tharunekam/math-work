import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals05

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 8 247384521 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c4) ⟨247384521,3602667064261727530972963,[2,4,7,0,6,8,1,5,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,6,8,1,5,3]) ∧ relabel (permFn 8 [2,4,7,0,6,8,1,5,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 247384521)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_27350347158519187, pairs8, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs9 : pairFamily 8 249481673 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c4) ⟨249481673,7835821106825126873000787,[0,1,2,6,4,5,3,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,6,4,5,3,7,8]) ∧ relabel (permFn 8 [0,1,2,6,4,5,3,7,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 249481673)) =
    family 9 7835821106825126873000787
  rw [Literals.family_8_27350347158519187, pairs9, Literals.family_9_7835821106825126873000787]
  decide +kernel

private theorem pairs10 : pairFamily 8 250530214 =
    {{0,2},{0,3},{0,6},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c4) ⟨250530214,16518481213350292192294755,[4,5,1,0,8,3,7,2,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,1,0,8,3,7,2,6]) ∧ relabel (permFn 8 [4,5,1,0,8,3,7,2,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 250530214)) =
    family 9 16518481213350292192294755
  rw [Literals.family_8_27350347158519187, pairs10, Literals.family_9_16518481213350292192294755]
  decide +kernel

private theorem pairs11 : pairFamily 8 250530249 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c4) ⟨250530249,17502505297259290625436499,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 250530249)) =
    family 9 17502505297259290625436499
  rw [Literals.family_8_27350347158519187, pairs11, Literals.family_9_17502505297259290625436499]
  decide +kernel

private theorem pairs12 : pairFamily 8 250532391 =
    {{0,1},{0,2},{0,3},{0,6},{1,4},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c4) ⟨250532391,17502505297404142623390547,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 250532391)) =
    family 9 17502505297404142623390547
  rw [Literals.family_8_27350347158519187, pairs12, Literals.family_9_17502505297404142623390547]
  decide +kernel

private theorem pairs13 : pairFamily 8 251054537 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c4) ⟨251054537,3607389430744322298279715,[2,4,7,1,5,8,0,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,1,5,8,0,6,3]) ∧ relabel (permFn 8 [2,4,7,1,5,8,0,6,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 251054537)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_27350347158519187, pairs13, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs14 : pairFamily 8 251316681 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c4) ⟨251316681,7835821106825126873000787,[0,1,2,6,7,5,3,4,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,6,7,5,3,4,8]) ∧ relabel (permFn 8 [0,1,2,6,7,5,3,4,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 251316681)) =
    family 9 7835821106825126873000787
  rw [Literals.family_8_27350347158519187, pairs14, Literals.family_9_7835821106825126873000787]
  decide +kernel

private theorem pairs15 : pairFamily 8 251447753 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row15 : RegisteredMap (stage .c4) ⟨251447753,3607389430744322298279715,[0,7,8,5,2,4,6,3,1]⟩ := by
  change Function.Bijective (permFn 8 [0,7,8,5,2,4,6,3,1]) ∧ relabel (permFn 8 [0,7,8,5,2,4,6,3,1]) (extend
    (family 8 27350347158519187) (pairFamily 8 251447753)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_27350347158519187, pairs15, Literals.family_9_3607389430744322298279715]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
