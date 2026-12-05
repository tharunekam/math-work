import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals02

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs32 : pairFamily 8 249181134 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,7},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row32 : RegisteredMap (stage .c2) ⟨249181134,17500582399887237343803171,[5,6,8,0,7,2,3,1,4]⟩ := by
  change Function.Bijective (permFn 8 [5,6,8,0,7,2,3,1,4]) ∧ relabel (permFn 8 [5,6,8,0,7,2,3,1,4]) (extend
    (family 8 30738491954281379) (pairFamily 8 249181134)) =
    family 9 17500582399887237343803171
  rw [Literals.family_8_30738491954281379, pairs32, Literals.family_9_17500582399887237343803171]
  decide +kernel

private theorem pairs33 : pairFamily 8 249418182 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row33 : RegisteredMap (stage .c2) ⟨249418182,2814179579688075508250403,[4,5,0,1,7,2,3,8,6]⟩ := by
  change Function.Bijective (permFn 8 [4,5,0,1,7,2,3,8,6]) ∧ relabel (permFn 8 [4,5,0,1,7,2,3,8,6]) (extend
    (family 8 30738491954281379) (pairFamily 8 249418182)) =
    family 9 2814179579688075508250403
  rw [Literals.family_8_30738491954281379, pairs33, Literals.family_9_2814179579688075508250403]
  decide +kernel

private theorem pairs34 : pairFamily 8 249672654 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,5},{2,6},{3,7},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row34 : RegisteredMap (stage .c2) ⟨249672654,17500582399887237343803171,[5,6,0,8,7,2,3,1,4]⟩ := by
  change Function.Bijective (permFn 8 [5,6,0,8,7,2,3,1,4]) ∧ relabel (permFn 8 [5,6,0,8,7,2,3,1,4]) (extend
    (family 8 30738491954281379) (pairFamily 8 249672654)) =
    family 9 17500582399887237343803171
  rw [Literals.family_8_30738491954281379, pairs34, Literals.family_9_17500582399887237343803171]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
