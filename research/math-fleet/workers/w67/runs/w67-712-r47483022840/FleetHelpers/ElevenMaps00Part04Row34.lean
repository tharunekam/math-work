import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs34 : pairFamily 8 266192967 =
    {{0,1},{0,2},{0,3},{0,7},{1,6},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row34 : RegisteredMap (stage .c0) ⟨266192967,17916298368255803648833379,[0,1,2,3,5,6,4,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,5,6,4,7,8]) ∧ relabel (permFn 8 [0,1,2,3,5,6,4,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 266192967)) =
    family 9 17916298368255803648833379
  rw [Literals.family_8_3716898485156771, pairs34, Literals.family_9_17916298368255803648833379]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
