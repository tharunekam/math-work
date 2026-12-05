import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals07

namespace FleetHelpers.ElevenBroadCases.Check7
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 9 67392462009 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c7) ⟨67392462009,1228997713655666791015021698410589859,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67392462009)) =
    family 10 1228997713655666791015021698410589859
  rw [Literals.family_9_2814179579688075508250403, pairs0, Literals.family_10_1228997713655666791015021698410589859]
  decide +kernel

private theorem pairs1 : pairFamily 9 67392560315 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c7) ⟨67392560315,1228997713662599815307684696289963683,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67392560315)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_2814179579688075508250403, pairs1, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs2 : pairFamily 9 67392560569 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c7) ⟨67392560569,1228997713662599815307684696289963683,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [1,0,2,3,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67392560569)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_2814179579688075508250403, pairs2, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs3 : pairFamily 9 67392560570 =
    {{0,2},{0,4},{0,5},{0,6},{0,8},{1,2},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c7) ⟨67392560570,1228997713662599815307689094336474659,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67392560570)) =
    family 10 1228997713662599815307689094336474659
  rw [Literals.family_9_2814179579688075508250403, pairs3, Literals.family_10_1228997713662599815307689094336474659]
  decide +kernel

private theorem pairs4 : pairFamily 9 67394591933 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{0,8},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c7) ⟨67394591933,1228997713662599815307684696289963683,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,3,2,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,3,2,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67394591933)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_2814179579688075508250403, pairs4, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs5 : pairFamily 9 67394592441 =
    {{0,1},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c7) ⟨67394592441,1228997713662599815307684696289963683,[1,0,3,2,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [1,0,3,2,4,5,6,7,8,9]) ∧ relabel (permFn 9 [1,0,3,2,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67394592441)) =
    family 10 1228997713662599815307684696289963683
  rw [Literals.family_9_2814179579688075508250403, pairs5, Literals.family_10_1228997713662599815307684696289963683]
  decide +kernel

private theorem pairs6 : pairFamily 9 67394592444 =
    {{0,3},{0,4},{0,5},{0,6},{0,8},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row6 : RegisteredMap (stage .c7) ⟨67394592444,1228997713662599815307689094336474659,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,3,2,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,3,2,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67394592444)) =
    family 10 1228997713662599815307689094336474659
  rw [Literals.family_9_2814179579688075508250403, pairs6, Literals.family_10_1228997713662599815307689094336474659]
  decide +kernel

private theorem pairs7 : pairFamily 9 67394658238 =
    {{0,2},{0,3},{0,4},{0,5},{0,6},{0,8},{1,2},{1,3},{1,4},{1,5},{1,6},{1,8},{2,3},{2,7},{3,7},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8}} := by decide +kernel
theorem row7 : RegisteredMap (stage .c7) ⟨67394658238,1228997940824597024175251013303528995,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  change Function.Bijective (permFn 9 [0,1,2,3,4,5,6,7,8,9]) ∧ relabel (permFn 9 [0,1,2,3,4,5,6,7,8,9]) (extend
    (family 9 2814179579688075508250403) (pairFamily 9 67394658238)) =
    family 10 1228997940824597024175251013303528995
  rw [Literals.family_9_2814179579688075508250403, pairs7, Literals.family_10_1228997940824597024175251013303528995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check7
