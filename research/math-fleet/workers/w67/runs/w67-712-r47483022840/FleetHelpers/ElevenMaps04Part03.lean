import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals05

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs24 : pairFamily 8 251578786 =
    {{0,2},{0,6},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row24 : RegisteredMap (stage .c4) ⟨251578786,15309555393735663058483043,[5,4,1,7,8,3,0,2,6]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,7,8,3,0,2,6]) ∧ relabel (permFn 8 [5,4,1,7,8,3,0,2,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578786)) =
    family 9 15309555393735663058483043
  rw [Literals.family_8_27350347158519187, pairs24, Literals.family_9_15309555393735663058483043]
  decide +kernel

private theorem pairs25 : pairFamily 8 251578817 =
    {{0,1},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row25 : RegisteredMap (stage .c4) ⟨251578817,17502505297259290625436499,[3,2,5,4,8,1,7,0,6]⟩ := by
  change Function.Bijective (permFn 8 [3,2,5,4,8,1,7,0,6]) ∧ relabel (permFn 8 [3,2,5,4,8,1,7,0,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578817)) =
    family 9 17502505297259290625436499
  rw [Literals.family_8_27350347158519187, pairs25, Literals.family_9_17502505297259290625436499]
  decide +kernel

private theorem pairs26 : pairFamily 8 251578824 =
    {{0,4},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c4) ⟨251578824,1189537791515338826774307,[5,8,4,2,0,7,3,1,6]⟩ := by
  change Function.Bijective (permFn 8 [5,8,4,2,0,7,3,1,6]) ∧ relabel (permFn 8 [5,8,4,2,0,7,3,1,6]) (extend
    (family 8 27350347158519187) (pairFamily 8 251578824)) =
    family 9 1189537791515338826774307
  rw [Literals.family_8_27350347158519187, pairs26, Literals.family_9_1189537791515338826774307]
  decide +kernel

private theorem pairs27 : pairFamily 8 251580935 =
    {{0,1},{0,2},{0,3},{1,4},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row27 : RegisteredMap (stage .c4) ⟨251580935,12671524385283643586505555,[5,4,1,0,3,2,8,6,7]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,0,3,2,8,6,7]) ∧ relabel (permFn 8 [5,4,1,0,3,2,8,6,7]) (extend
    (family 8 27350347158519187) (pairFamily 8 251580935)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_27350347158519187, pairs27, Literals.family_9_12671524385283643586505555]
  decide +kernel

private theorem pairs28 : pairFamily 8 251580963 =
    {{0,1},{0,2},{0,6},{1,4},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row28 : RegisteredMap (stage .c4) ⟨251580963,12671524385283643586505555,[5,4,1,8,3,2,0,6,7]⟩ := by
  change Function.Bijective (permFn 8 [5,4,1,8,3,2,0,6,7]) ∧ relabel (permFn 8 [5,4,1,8,3,2,0,6,7]) (extend
    (family 8 27350347158519187) (pairFamily 8 251580963)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_27350347158519187, pairs28, Literals.family_9_12671524385283643586505555]
  decide +kernel

private theorem pairs29 : pairFamily 8 251581001 =
    {{0,1},{0,4},{0,7},{1,4},{1,7},{2,4},{2,5},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row29 : RegisteredMap (stage .c4) ⟨251581001,3607389430375303003174691,[0,7,8,5,2,4,6,3,1]⟩ := by
  change Function.Bijective (permFn 8 [0,7,8,5,2,4,6,3,1]) ∧ relabel (permFn 8 [0,7,8,5,2,4,6,3,1]) (extend
    (family 8 27350347158519187) (pairFamily 8 251581001)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_27350347158519187, pairs29, Literals.family_9_3607389430375303003174691]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
