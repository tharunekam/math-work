import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals06
import FleetHelpers.ElevenLiterals07
import FleetHelpers.ElevenLiterals08
import FleetHelpers.ElevenLiterals10

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs40 : pairFamily 9 40460103518 =
    {{0,2},{0,3},{0,4},{0,5},{0,7},{1,2},{1,3},{1,4},{1,5},{1,7},{2,6},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,8},{5,6},{5,8},{7,8}} := by decide +kernel
theorem row40 : RegisteredMap (stage .c32) ⟨40460103518,950814800120264502385234662842429027,[2,3,5,6,0,9,1,4,7,8]⟩ := by
  change Function.Bijective (permFn 9 [2,3,5,6,0,9,1,4,7,8]) ∧ relabel (permFn 9 [2,3,5,6,0,9,1,4,7,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 40460103518)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs40, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs41 : pairFamily 9 45415357625 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row41 : RegisteredMap (stage .c32) ⟨45415357625,1228997713655666791015021698410589859,[0,1,2,3,4,5,6,9,8,7]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,9,8,7]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,9,8,7]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 45415357625)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_17916298368533164046874403, pairs41, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs42 : pairFamily 9 45616669617 =
    {{0,1},{0,5},{0,6},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row42 : RegisteredMap (stage .c32) ⟨45616669617,950814800120264502385234662842429027,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 45616669617)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs42, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs43 : pairFamily 9 45616683079 =
    {{0,1},{0,2},{0,3},{0,7},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row43 : RegisteredMap (stage .c32) ⟨45616683079,950814800120264502385234662842429027,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 45616683079)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs43, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs44 : pairFamily 9 45616683185 =
    {{0,1},{0,5},{0,6},{0,8},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,6},{4,7},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row44 : RegisteredMap (stage .c32) ⟨45616683185,1192094463611175315614417758961004067,[4,5,0,1,7,2,3,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,7,2,3,9,6,8]) ∧ relabel (permFn 9 [4,5,0,1,7,2,3,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 45616683185)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs44, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

private theorem pairs45 : pairFamily 9 46556193705 =
    {{0,1},{0,4},{0,6},{0,8},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row45 : RegisteredMap (stage .c32) ⟨46556193705,950814800120264502385234662842429027,[1,0,2,3,5,4,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,5,4,6,7,9,8]) ∧ relabel (permFn 9 [1,0,2,3,5,4,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46556193705)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs45, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs46 : pairFamily 9 46556206151 =
    {{0,1},{0,2},{0,3},{0,7},{1,4},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row46 : RegisteredMap (stage .c32) ⟨46556206151,950814800120264502385234662842429027,[0,1,2,3,5,4,6,7,9,8]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,5,4,6,7,9,8]) ∧ relabel (permFn 9 [0,1,2,3,5,4,6,7,9,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46556206151)) =
    family 10 950814800120264502385234662842429027
  rw [Literals.family_9_17916298368533164046874403, pairs46, Literals.family_10_950814800120264502385234662842429027]
  decide +kernel

private theorem pairs47 : pairFamily 9 46556206249 =
    {{0,1},{0,4},{0,6},{0,8},{1,4},{1,6},{1,8},{2,4},{2,5},{2,6},{2,8},{3,4},{3,5},{3,6},{3,8},{4,5},{4,7},{5,6},{5,7},{6,7},{7,8}} := by decide +kernel
theorem row47 : RegisteredMap (stage .c32) ⟨46556206249,1192094463611175315614417758961004067,[4,5,0,1,2,7,3,9,6,8]⟩ := by
  change Function.Bijective (permFn 9 [4,5,0,1,2,7,3,9,6,8]) ∧ relabel (permFn 9 [4,5,0,1,2,7,3,9,6,8]) (extend
    (family 9 17916298368533164046874403) (pairFamily 9 46556206249)) =
    family 10 1192094463611175315614417758961004067
  rw [Literals.family_9_17916298368533164046874403, pairs47, Literals.family_10_1192094463611175315614417758961004067]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
