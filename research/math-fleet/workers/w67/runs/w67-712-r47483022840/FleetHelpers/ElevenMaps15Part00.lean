import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals09

namespace FleetHelpers.ElevenBroadCases.Check15
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 23048644558 =
    {{0,2},{0,3},{0,4},{0,7},{0,8},{1,2},{1,3},{1,4},{1,7},{1,8},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,8},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c15) ⟨23048644558,379684804002593477574767512307625507,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 1189537791515338826774307) (pairFamily 9 23048644558)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_1189537791515338826774307, pairs0, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check15
