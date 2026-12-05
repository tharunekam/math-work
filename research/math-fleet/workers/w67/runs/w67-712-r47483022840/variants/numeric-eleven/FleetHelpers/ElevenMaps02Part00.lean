import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check2
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c2) ⟨33264590,1189537791515338826774307,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 33264590 1189537791515338826774307 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c2) ⟨49207782,17500582399887237343803171,[2,3,5,6,8,0,1,4,7]⟩ := by
  have hp : [2,3,5,6,8,0,1,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 49207782 17500582399887237343803171 [2,3,5,6,8,0,1,4,7]
  decide +kernel

theorem row2 : RegisteredMap (stage .c2) ⟨49763798,17500582399887237343803171,[2,3,5,6,8,1,0,4,7]⟩ := by
  have hp : [2,3,5,6,8,1,0,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 49763798 17500582399887237343803171 [2,3,5,6,8,1,0,4,7]
  decide +kernel

theorem row3 : RegisteredMap (stage .c2) ⟨50041806,3002926520937282588833571,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 50041806 3002926520937282588833571 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c2) ⟨50319814,2809452601659924991112995,[4,5,0,1,7,2,3,8,6]⟩ := by
  have hp : [4,5,0,1,7,2,3,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 50319814 2809452601659924991112995 [4,5,0,1,7,2,3,8,6]
  decide +kernel

theorem row5 : RegisteredMap (stage .c2) ⟨56802286,3299250415199271208810275,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 56802286 3299250415199271208810275 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row6 : RegisteredMap (stage .c2) ⟨57293806,3299250415199271208810275,[0,1,3,2,4,8,6,7,5]⟩ := by
  have hp : [0,1,3,2,4,8,6,7,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 57293806 3299250415199271208810275 [0,1,3,2,4,8,6,7,5]
  decide +kernel

theorem row7 : RegisteredMap (stage .c2) ⟨57318382,3607389430375303003174691,[2,3,5,6,8,0,1,4,7]⟩ := by
  have hp : [2,3,5,6,8,0,1,4,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 30738491954281379 57318382 3607389430375303003174691 [2,3,5,6,8,0,1,4,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check2
