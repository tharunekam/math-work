import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.ElevenLiterals00
import FleetHelpers.ElevenLiterals01
import FleetHelpers.ElevenLiterals02

namespace FleetHelpers.ElevenBroadCases.Check1
open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem pairs0 : pairFamily 8 66814926 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{2,5},{2,6},{2,7},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6}} := by decide +kernel
theorem row0 : RegisteredMap (stage .c1) ⟨66814926,3607389430375303003174691,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738440985099171) (pairFamily 8 66814926)) =
    family 9 3607389430375303003174691
  rw [Literals.family_8_30738440985099171, pairs0, Literals.family_9_3607389430375303003174691]
  decide +kernel

private theorem pairs1 : pairFamily 8 220061241 =
    {{0,1},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row1 : RegisteredMap (stage .c1) ⟨220061241,15498446729198069113354083,[1,0,2,3,4,5,6,8,7]⟩ := by
  change Function.Bijective (permFn 8 [1,0,2,3,4,5,6,8,7]) ∧ relabel (permFn 8 [1,0,2,3,4,5,6,8,7]) (extend
    (family 8 30738440985099171) (pairFamily 8 220061241)) =
    family 9 15498446729198069113354083
  rw [Literals.family_8_30738440985099171, pairs1, Literals.family_9_15498446729198069113354083]
  decide +kernel

private theorem pairs2 : pairFamily 8 220085819 =
    {{0,1},{0,2},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,3},{2,7},{3,4},{3,5},{3,6},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row2 : RegisteredMap (stage .c1) ⟨220085819,15309555393735663058483043,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738440985099171) (pairFamily 8 220085819)) =
    family 9 15309555393735663058483043
  rw [Literals.family_8_30738440985099171, pairs2, Literals.family_9_15309555393735663058483043]
  decide +kernel

private theorem pairs3 : pairFamily 8 220331581 =
    {{0,1},{0,3},{0,4},{0,5},{0,6},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{3,7},{4,7},{5,7},{6,7}} := by decide +kernel
theorem row3 : RegisteredMap (stage .c1) ⟨220331581,15309555393735663058483043,[0,1,3,8,4,5,6,7,2]⟩ := by
  change Function.Bijective (permFn 8 [0,1,3,8,4,5,6,7,2]) ∧ relabel (permFn 8 [0,1,3,8,4,5,6,7,2]) (extend
    (family 8 30738440985099171) (pairFamily 8 220331581)) =
    family 9 15309555393735663058483043
  rw [Literals.family_8_30738440985099171, pairs3, Literals.family_9_15309555393735663058483043]
  decide +kernel

private theorem pairs4 : pairFamily 8 249140174 =
    {{0,2},{0,3},{0,4},{0,7},{1,2},{1,3},{1,4},{1,7},{2,5},{2,6},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row4 : RegisteredMap (stage .c1) ⟨249140174,17500582399887237343803171,[0,1,2,3,4,5,6,7,8]⟩ := by
  change Function.Bijective (permFn 8 [0,1,2,3,4,5,6,7,8]) ∧ relabel (permFn 8 [0,1,2,3,4,5,6,7,8]) (extend
    (family 8 30738440985099171) (pairFamily 8 249140174)) =
    family 9 17500582399887237343803171
  rw [Literals.family_8_30738440985099171, pairs4, Literals.family_9_17500582399887237343803171]
  decide +kernel

private theorem pairs5 : pairFamily 8 249418182 =
    {{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,4},{2,5},{2,6},{3,4},{3,5},{3,6},{4,5},{4,6},{5,6},{5,7},{6,7}} := by decide +kernel
theorem row5 : RegisteredMap (stage .c1) ⟨249418182,2809452601659924991112995,[4,6,0,1,7,2,3,8,5]⟩ := by
  change Function.Bijective (permFn 8 [4,6,0,1,7,2,3,8,5]) ∧ relabel (permFn 8 [4,6,0,1,7,2,3,8,5]) (extend
    (family 8 30738440985099171) (pairFamily 8 249418182)) =
    family 9 2809452601659924991112995
  rw [Literals.family_8_30738440985099171, pairs5, Literals.family_9_2809452601659924991112995]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check1
