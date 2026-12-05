import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs26 : pairFamily 8 265671110 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row26 : RegisteredMap (stage .c0) ⟨265671110,8244891811616130649224995,[2,3,4,6,0,8,1,5,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,4,6,0,8,1,5,7]) ∧ relabel (permFn 8 [2,3,4,6,0,8,1,5,7]) (extend
    (family 8 3716898485156771) (pairFamily 8 265671110)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs26, Literals.family_9_8244891811616130649224995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
