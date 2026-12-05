import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals05
import FleetHelpers.ElevenLiterals09
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check30
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 29259142089 =
    {{0,1},{0,4},{0,7},{0,8},{1,2},{1,3},{1,6},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,7},{6,7},{6,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c30) ⟨29259142089,620640402966432866142467703215994579,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 17502505297404142623390547) (pairFamily 9 29259142089)) =
    family 10 620640402966432866142467703215994579
  rw [Literals.family_9_17502505297404142623390547, pairs0, Literals.family_10_620640402966432866142467703215994579]
  decide +kernel

private theorem pairs1 : pairFamily 9 29259158345 =
    {{0,1},{0,4},{0,7},{1,2},{1,3},{1,6},{1,8},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,7},{6,7},{6,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c30) ⟨29259158345,379684804002593477574767512307625507,[5,9,4,2,0,7,3,1,8,6]⟩ := by
  change Function.Bijective (permFn 9 [5,9,4,2,0,7,3,1,8,6]) ∧ relabel (permFn 9 [5,9,4,2,0,7,3,1,8,6]) (extend
    (family 9 17502505297404142623390547) (pairFamily 9 29259158345)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_17502505297404142623390547, pairs1, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

private theorem pairs2 : pairFamily 9 29259158472 =
    {{0,4},{0,7},{0,8},{1,2},{1,3},{1,6},{1,8},{2,4},{2,5},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{5,6},{5,7},{6,7},{6,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c30) ⟨29259158472,379684804002593477574767512307625507,[5,8,4,2,0,7,3,1,9,6]⟩ := by
  change Function.Bijective (permFn 9 [5,8,4,2,0,7,3,1,9,6]) ∧ relabel (permFn 9 [5,8,4,2,0,7,3,1,9,6]) (extend
    (family 9 17502505297404142623390547) (pairFamily 9 29259158472)) =
    family 10 379684804002593477574767512307625507
  rw [Literals.family_9_17502505297404142623390547, pairs2, Literals.family_10_379684804002593477574767512307625507]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check30
