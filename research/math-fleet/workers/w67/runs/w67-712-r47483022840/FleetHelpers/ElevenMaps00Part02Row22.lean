import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs22 : pairFamily 8 261998151 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,5},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row22 : RegisteredMap (stage .c0) ⟨261998151,15498446729198069113354083,[0,1,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 261998151)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_3716898485156771, pairs22, Literals.family_9_15498446729198069113354083]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
