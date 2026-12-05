import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs11 : pairFamily 8 199325142 =
    {{0,2},{0,3},{0,5},{0,7},{1,2},{1,3},{1,5},{1,7},{2,3},{2,4},{2,6},{3,7},{4,5},{4,6},{4,7},{5,6},{6,7}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c0) ⟨199325142,2809452601659924991112995,[0,1,2,7,4,6,5,3,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,7,4,6,5,3,8]) ∧ relabel (permFn 8 [0,1,2,7,4,6,5,3,8]) (extend
    (family 8 3716898485156771) (pairFamily 8 199325142)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_3716898485156771, pairs11, Literals.family_9_2809452601659924991112995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
