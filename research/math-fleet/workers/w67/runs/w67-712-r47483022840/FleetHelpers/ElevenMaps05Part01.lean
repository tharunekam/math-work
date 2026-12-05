import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals03
import FleetHelpers.ElevenLiterals04
import FleetHelpers.ElevenLiterals05
import FleetHelpers.ElevenLiterals06

namespace FleetHelpers.ElevenBroadCases.Check5
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 8 183421414 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c5) ⟨183421414,16295349531857100853933859,[4,5,1,0,2,3,7,8,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,1,0,2,3,7,8,6]) ∧ relabel (permFn 8 [4,5,1,0,2,3,7,8,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 183421414)) =
    family 9 16295349531857100853933859
  rw [Literals.family_8_57735883567118771, pairs8, Literals.family_9_16295349531857100853933859]
  decide +kernel

private theorem pairs9 : pairFamily 8 183445990 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,6},{2,3},{2,6},{2,7},{3,4},{3,5},{3,7},{4,5},{4,6},{5,6},{6,7}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c5) ⟨183445990,3299250415199271208810275,[2,4,7,0,8,5,1,3,6]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,8,5,1,3,6]) ∧ relabel (permFn 8 [2,4,7,0,8,5,1,3,6]) (extend
    (family 8 57735883567118771) (pairFamily 8 183445990)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_57735883567118771, pairs9, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs10 : pairFamily 8 191572910 =
    {{0,2},{0,3},{0,4},{0,6},{1,2},{1,3},{1,4},{1,6},{2,3},{2,6},{2,7},{3,5},{3,7},{4,5},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c5) ⟨191572910,12671524385283643586505555,[0,1,2,3,5,7,6,8,4]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,7,6,8,4]) ∧ relabel (permFn 8 [0,1,2,3,5,7,6,8,4]) (extend
    (family 8 57735883567118771) (pairFamily 8 191572910)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_57735883567118771, pairs10, Literals.family_9_12671524385283643586505555]
  decide +kernel

private theorem pairs11 : pairFamily 8 191572966 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,4},{1,6},{2,3},{2,6},{2,7},{3,5},{3,7},{4,5},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c5) ⟨191572966,3602665920347422178866979,[2,4,7,0,8,6,1,3,5]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,8,6,1,3,5]) ∧ relabel (permFn 8 [2,4,7,0,8,6,1,3,5]) (extend
    (family 8 57735883567118771) (pairFamily 8 191572966)) =
    family 9 3602665920347422178866979
  rw [Literals.family_8_57735883567118771, pairs11, Literals.family_9_3602665920347422178866979]
  decide +kernel

private theorem pairs12 : pairFamily 8 216477110 =
    {{0,2},{0,3},{0,5},{0,6},{1,2},{1,3},{1,5},{1,6},{2,3},{2,6},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c5) ⟨216477110,12671524385283643586505555,[0,1,2,3,7,5,6,8,4]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,7,5,6,8,4]) ∧ relabel (permFn 8 [0,1,2,3,7,5,6,8,4]) (extend
    (family 8 57735883567118771) (pairFamily 8 216477110)) =
    family 9 12671524385283643586505555
  rw [Literals.family_8_57735883567118771, pairs12, Literals.family_9_12671524385283643586505555]
  decide +kernel

private theorem pairs13 : pairFamily 8 216477158 =
    {{0,2},{0,3},{0,6},{0,7},{1,2},{1,3},{1,5},{1,6},{2,3},{2,6},{2,7},{3,4},{3,7},{4,5},{4,6},{5,7},{6,7}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c5) ⟨216477158,3602665920347422178866979,[2,4,7,0,6,8,1,3,5]⟩ := by
  change Function.Bijective (permFn 8 [2,4,7,0,6,8,1,3,5]) ∧ relabel (permFn 8 [2,4,7,0,6,8,1,3,5]) (extend
    (family 8 57735883567118771) (pairFamily 8 216477158)) =
    family 9 3602665920347422178866979
  rw [Literals.family_8_57735883567118771, pairs13, Literals.family_9_3602665920347422178866979]
  decide +kernel

private theorem pairs14 : pairFamily 8 220409790 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{1,2},{1,3},{1,4},{1,5},{1,6},{2,3},{2,6},{2,7},{3,7},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c5) ⟨220409790,15309555393735663058483043,[0,1,3,8,5,6,2,7,4]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,8,5,6,2,7,4]) ∧ relabel (permFn 8 [0,1,3,8,5,6,2,7,4]) (extend
    (family 8 57735883567118771) (pairFamily 8 220409790)) =
    family 9 15309555393735663058483043
  rw [Literals.family_8_57735883567118771, pairs14, Literals.family_9_15309555393735663058483043]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check5
