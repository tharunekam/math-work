import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08

namespace FleetHelpers.ElevenBroadCases.Check9
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 33770922950 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c9) ⟨33770922950,1192094463611175315614417758961004067,[6,4,0,1,7,2,3,9,8,5]⟩ := by
  change Function.Bijective (permFn 9 [6,4,0,1,7,2,3,9,8,5]) ∧ relabel (permFn 9 [6,4,0,1,7,2,3,9,8,5]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 33770922950)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_15498446729198069113354083, pairs0, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs1 : pairFamily 9 36236584782 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c9) ⟨36236584782,1192084322406373489779205803084590755,[1,0,2,3,6,4,5,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,6,4,5,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,6,4,5,7,9,8]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 36236584782)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_15498446729198069113354083, pairs1, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs2 : pairFamily 9 46690427718 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c9) ⟨46690427718,950814800120264502385234662842429027,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 46690427718)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_15498446729198069113354083, pairs2, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs3 : pairFamily 9 46956701518 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c9) ⟨46956701518,1228997713662599815307689094336474659,[3,2,4,5,8,0,1,6,9,7]⟩ := by
  change Function.Bijective (permFn 9 [3,2,4,5,8,0,1,6,9,7]) ∧ relabel (permFn 9 [3,2,4,5,8,0,1,6,9,7]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 46956701518)) =
    family 10 1228997713662599815307689094336474659
  rw [Literals.family_9_15498446729198069113354083, pairs3, Literals.family_10_1228997713662599815307689094336474659]
  decide +kernel

private theorem pairs4 : pairFamily 9 46956865358 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{1,8},{2,3},{2,7},{2,8},{3,5},{3,6},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c9) ⟨46956865358,1192084322406373489779205803084590755,[1,0,7,2,6,4,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,7,2,6,4,5,3,9,8]) ∧ relabel (permFn 9 [1,0,7,2,6,4,5,3,9,8]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 46956865358)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_15498446729198069113354083, pairs4, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

private theorem pairs5 : pairFamily 9 46960928590 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{1,8},{2,3},{2,5},{2,6},{2,8},{3,7},{3,8},{4,5},{4,6},{4,8},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c9) ⟨46960928590,1192084322406373489779205803084590755,[1,0,2,7,6,4,5,3,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,7,6,4,5,3,9,8]) ∧ relabel (permFn 9 [1,0,2,7,6,4,5,3,9,8]) (extend
    (family 9 15498446729198069113354083) (pairFamily 9 46960928590)) =
    family 10 1192084322406373489779205803084590755
  rw [Literals.family_9_15498446729198069113354083, pairs5, Literals.family_10_1192084322406373489779205803084590755]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check9
