import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals05
import FleetHelpers.ElevenLiterals08

namespace FleetHelpers.ElevenBroadCases.Check29
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 29259142089 =
    {{0,1},{0,4},{0,7},{0,8},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,7},{6,7},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c29) ⟨29259142089,855104802653499003692692999949233827,[1,9,8,5,2,4,6,3,7,0]⟩ := by
  change Function.Bijective (permFn 9 [1,9,8,5,2,4,6,3,7,0]) ∧ relabel (permFn 9 [1,9,8,5,2,4,6,3,7,0]) (extend
    (family 9 17502505297259290625436499) (pairFamily 9 29259142089)) =
    family 10 855104802653499003692692999949233827
  rw [Literals.family_9_17502505297259290625436499, pairs0, Literals.family_10_855104802653499003692692999949233827]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check29
