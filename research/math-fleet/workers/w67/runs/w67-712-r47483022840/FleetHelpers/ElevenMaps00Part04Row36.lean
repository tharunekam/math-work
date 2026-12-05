import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs36 : pairFamily 8 266195270 =
    {{0,2},{0,3},{0,7},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row36 : RegisteredMap (stage .c0) ⟨266195270,15498446729303905697462051,[4,5,8,0,2,3,7,1,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,8,0,2,3,7,1,6]) ∧ relabel (permFn 8 [4,5,8,0,2,3,7,1,6]) (extend
    (family 8 3716898485156771) (pairFamily 8 266195270)) =
    family 9 15498446729303905697462051
  rw [Literals.family_8_3716898485156771, pairs36, Literals.family_9_15498446729303905697462051]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
