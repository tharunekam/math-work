import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs15 : pairFamily 8 249140174 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row15 : RegisteredMap (stage .c0) ⟨249140174,2814179579688075508250403,[2,3,4,5,8,0,1,6,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,5,8,0,1,6,7]) ∧ relabel (permFn 8 [2,3,4,5,8,0,1,6,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 249140174)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_3716898485156771, pairs15, Literals.family_9_2814179579688075508250403]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
