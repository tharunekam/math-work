import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs17 : pairFamily 8 249418182 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row17 : RegisteredMap (stage .c0) ⟨249418182,8244891811616130649224995,[0,1,2,3,6,4,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,6,4,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,6,4,5,7,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 249418182)) =
    family 9 8244891811616130649224995
  rw [Literals.family_8_3716898485156771, pairs17, Literals.family_9_8244891811616130649224995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
