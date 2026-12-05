import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check12
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 45415365817 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c12) ⟨45415365817,1192084322406373489779205803084590755,[0,1,2,3,6,4,5,9,8,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,6,4,5,9,8,7]) ∧ relabel (permFn 9 [0,1,2,3,6,4,5,9,8,7]) (extend
    (family 9 3607389430375303003174691) (pairFamily 9 45415365817)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_3607389430375303003174691, pairs0, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs1 : pairFamily 9 45885126833 =
    {{0,1},{0,5},{0,6},{0,8},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c12) ⟨45885126833,855104802653499003692692999949233827,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 3607389430375303003174691) (pairFamily 9 45885126833)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_3607389430375303003174691, pairs1, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

private theorem pairs2 : pairFamily 9 66855599289 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c12) ⟨66855599289,1228997713662599815307689094336474659,[2,3,4,5,8,0,1,9,7,6]⟩ := by
  change Function.Bijective (permFn 9 [2,3,4,5,8,0,1,9,7,6]) ∧ relabel (permFn 9 [2,3,4,5,8,0,1,9,7,6]) (extend
    (family 9 3607389430375303003174691) (pairFamily 9 66855599289)) =
    family 10 1228997713662599815307689094336474659
  rw [Literals.family_9_3607389430375303003174691, pairs2, Literals.family_10_1228997713662599815307689094336474659]
  decide +kernel

private theorem pairs3 : pairFamily 9 66855697595 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c12) ⟨66855697595,1228533753233421830776333199022485155,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 3607389430375303003174691) (pairFamily 9 66855697595)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_3607389430375303003174691, pairs3, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

private theorem pairs4 : pairFamily 9 66857729213 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,7},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c12) ⟨66857729213,1228533753233421830776333199022485155,[0,1,3,9,4,5,6,7,8,2]⟩ := by
  change Function.Bijective (permFn 9 [0,1,3,9,4,5,6,7,8,2]) ∧ relabel (permFn 9 [0,1,3,9,4,5,6,7,8,2]) (extend
    (family 9 3607389430375303003174691) (pairFamily 9 66857729213)) =
    family 10 1228533753233421830776333199022485155
  rw [Literals.family_9_3607389430375303003174691, pairs4, Literals.family_10_1228533753233421830776333199022485155]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check12
