import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals08

namespace FleetHelpers.ElevenBroadCases.Check10
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 33770922950 =
    {{0,2},{0,3},{0,7},{0,8},{1,2},{1,3},{1,7},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6},{5,7},{5,8},{6,7},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c10) ⟨33770922950,950814800120264502385234662842429027,[0,9,2,3,4,5,6,7,8,1]⟩ := by
  change Function.Bijective (permFn 9 [0,9,2,3,4,5,6,7,8,1]) ∧ relabel (permFn 9 [0,9,2,3,4,5,6,7,8,1]) (extend
    (family 9 15498446729303905697462051) (pairFamily 9 33770922950)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_15498446729303905697462051, pairs0, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check10
