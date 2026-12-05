import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check1
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c1) ⟨66814926,3607389430375303003174691,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 66814926 3607389430375303003174691 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c1) ⟨220061241,15498446729198069113354083,[1,0,2,3,4,5,6,8,7]⟩ := by
  have hp : [1,0,2,3,4,5,6,8,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 220061241 15498446729198069113354083 [1,0,2,3,4,5,6,8,7]
  decide +kernel

theorem row2 : RegisteredMap (stage .c1) ⟨220085819,15309555393735663058483043,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 220085819 15309555393735663058483043 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row3 : RegisteredMap (stage .c1) ⟨220331581,15309555393735663058483043,[0,1,3,8,4,5,6,7,2]⟩ := by
  have hp : [0,1,3,8,4,5,6,7,2].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 220331581 15309555393735663058483043 [0,1,3,8,4,5,6,7,2]
  decide +kernel

theorem row4 : RegisteredMap (stage .c1) ⟨249140174,17500582399887237343803171,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 249140174 17500582399887237343803171 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c1) ⟨249418182,2809452601659924991112995,[4,6,0,1,7,2,3,8,5]⟩ := by
  have hp : [4,6,0,1,7,2,3,8,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738440985099171 249418182 2809452601659924991112995 [4,6,0,1,7,2,3,8,5]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check1
