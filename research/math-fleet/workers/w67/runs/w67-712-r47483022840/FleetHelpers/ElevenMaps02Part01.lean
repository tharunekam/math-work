import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02
import FleetHelpers.ElevenLiterals03

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs8 : pairFamily 8 58430414 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,7},{5,6}} := by decide +kernel
theorem row8 : RegisteredMap (stage .c2) ⟨58430414,3305157975840939882510115,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 58430414)) =
    family 9 3305157975840939882510115
  rw [Literals.family_8_30738491954281379, pairs8, Literals.family_9_3305157975840939882510115]
  decide +kernel

private theorem pairs9 : pairFamily 8 61028318 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,6},{2,7},{3,7},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row9 : RegisteredMap (stage .c2) ⟨61028318,3299250415199271208810275,[0,1,2,3,4,6,8,7,5]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,8,7,5]) ∧ relabel (permFn 8 [0,1,2,3,4,6,8,7,5]) (extend
    (family 8 30738491954281379) (pairFamily 8 61028318)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_30738491954281379, pairs9, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs10 : pairFamily 8 62011358 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,3},{2,7},{3,6},{3,7},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row10 : RegisteredMap (stage .c2) ⟨62011358,3299250415199271208810275,[0,1,3,2,4,6,8,7,5]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,2,4,6,8,7,5]) ∧ relabel (permFn 8 [0,1,3,2,4,6,8,7,5]) (extend
    (family 8 30738491954281379) (pairFamily 8 62011358)) =
    family 9 3299250415199271208810275
  rw [Literals.family_8_30738491954281379, pairs10, Literals.family_9_3299250415199271208810275]
  decide +kernel

private theorem pairs11 : pairFamily 8 62068702 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,6},{2,7},{3,6},{3,7},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row11 : RegisteredMap (stage .c2) ⟨62068702,3607389430375303003174691,[2,3,5,6,8,1,0,4,7]⟩ := by
  change Function.Bijective (permFn 8 [2,3,5,6,8,1,0,4,7]) ∧ relabel (permFn 8 [2,3,5,6,8,1,0,4,7]) (extend
    (family 8 30738491954281379) (pairFamily 8 62068702)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_30738491954281379, pairs11, Literals.family_9_3607389430375303003174691]
  decide +kernel

private theorem pairs12 : pairFamily 8 62624718 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row12 : RegisteredMap (stage .c2) ⟨62624718,3305157975840939882510115,[0,1,2,3,4,6,5,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,6,5,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,6,5,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 62624718)) =
    family 9 3305157975840939882510115
  rw [Literals.family_8_30738491954281379, pairs12, Literals.family_9_3305157975840939882510115]
  decide +kernel

private theorem pairs13 : pairFamily 8 64721870 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{2,7},{3,5},{3,6},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row13 : RegisteredMap (stage .c2) ⟨64721870,3597944697778857885759267,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 64721870)) =
    family 9 3597944697778857885759267
  rw [Literals.family_8_30738491954281379, pairs13, Literals.family_9_3597944697778857885759267]
  decide +kernel

private theorem pairs14 : pairFamily 8 65254350 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,5},{2,6},{2,7},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row14 : RegisteredMap (stage .c2) ⟨65254350,3601486481648209374410531,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 65254350)) =
    family 9 3601486481648209374410531
  rw [Literals.family_8_30738491954281379, pairs14, Literals.family_9_3601486481648209374410531]
  decide +kernel

private theorem pairs15 : pairFamily 8 65745870 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,3},{2,6},{2,7},{3,5},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row15 : RegisteredMap (stage .c2) ⟨65745870,3602665920347422178866979,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738491954281379) (pairFamily 8 65745870)) =
    family 9 3602665920347422178866979
  rw [Literals.family_8_30738491954281379, pairs15, Literals.family_9_3602665920347422178866979]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
