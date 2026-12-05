import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals05

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 117361097 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c4) ⟨117361097,7835821106825126873000787,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 117361097)) =
    family 9 7835821106825126873000787
  rw [Literals.family_8_27350347158519187, pairs0, Literals.family_9_7835821106825126873000787]
  decide +kernel

private theorem pairs1 : pairFamily 8 180275673 =
    {{0,1},{0,4},{0,5},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c4) ⟨180275673,3601486481648209374410531,[2,4,7,0,5,8,1,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,6,3]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,6,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 180275673)) =
    family 9 3601486481648209374410531
  rw [Literals.family_8_27350347158519187, pairs1, Literals.family_9_3601486481648209374410531]
  decide +kernel

private theorem pairs2 : pairFamily 8 180278873 =
    {{0,1},{0,4},{0,5},{0,7},{1,4},{1,5},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c4) ⟨180278873,16295201966911710432261923,[2,3,5,4,0,1,8,7,6]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,4,0,1,8,7,6]) ∧ relabel (permFn 8 [2,3,5,4,0,1,8,7,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 180278873)) =
    family 9 16295201966911710432261923
  rw [Literals.family_8_27350347158519187, pairs2, Literals.family_9_16295201966911710432261923]
  decide +kernel

private theorem pairs3 : pairFamily 8 184469961 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c4) ⟨184469961,3602667064261727530972963,[2,4,7,0,5,8,1,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,6,3]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,6,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 184469961)) =
    family 9 3602667064261727530972963
  rw [Literals.family_8_27350347158519187, pairs3, Literals.family_9_3602667064261727530972963]
  decide +kernel

private theorem pairs4 : pairFamily 8 184469969 =
    {{0,1},{0,5},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c4) ⟨184469969,12671524385283643586505555,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 184469969)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_27350347158519187, pairs4, Literals.family_9_12671524385283643586505555]
  decide +kernel

private theorem pairs5 : pairFamily 8 218024393 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c4) ⟨218024393,3607389430744322298279715,[2,4,7,0,5,8,1,6,3]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,5,8,1,6,3]) ∧ relabel (permFn 8 [2,4,7,0,5,8,1,6,3]) (extend
    (family 8 27350347158519187) (pairFamily 8 218024393)) =
    family 9 3607389430744322298279715
  rw [Literals.family_8_27350347158519187, pairs5, Literals.family_9_3607389430744322298279715]
  decide +kernel

private theorem pairs6 : pairFamily 8 243190217 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c4) ⟨243190217,7835821106825126873000787,[0,1,2,3,7,5,6,4,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,7,5,6,4,8]) ∧ relabel (permFn 8 [0,1,2,3,7,5,6,4,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 243190217)) =
    family 9 7835821106825126873000787
  rw [Literals.family_8_27350347158519187, pairs6, Literals.family_9_7835821106825126873000787]
  decide +kernel

private theorem pairs7 : pairFamily 8 247384473 =
    {{0,1},{0,4},{0,5},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c4) ⟨247384473,12671524385283643586505555,[0,1,2,3,7,5,6,4,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,7,5,6,4,8]) ∧ relabel (permFn 8 [0,1,2,3,7,5,6,4,8]) (extend
    (family 8 27350347158519187) (pairFamily 8 247384473)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_27350347158519187, pairs7, Literals.family_9_12671524385283643586505555]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
