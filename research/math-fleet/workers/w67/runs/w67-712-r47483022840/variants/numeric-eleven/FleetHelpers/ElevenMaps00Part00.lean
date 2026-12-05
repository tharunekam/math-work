import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check0
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c0) ⟨49207782,2809452601659924991112995,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 49207782 2809452601659924991112995 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c0) ⟨49763798,2809452601659924991112995,[0,1,2,3,4,6,5,7,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 49763798 2809452601659924991112995 [0,1,2,3,4,6,5,7,8]
  decide +kernel

theorem row2 : RegisteredMap (stage .c0) ⟨50041806,2809452601659924991112995,[0,1,2,3,6,4,5,7,8]⟩ := by
  have hp : [0,1,2,3,6,4,5,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 50041806 2809452601659924991112995 [0,1,2,3,6,4,5,7,8]
  decide +kernel

theorem row3 : RegisteredMap (stage .c0) ⟨50319814,2814179579688075508250403,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 50319814 2814179579688075508250403 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c0) ⟨130865638,2814179579688075508250403,[2,3,4,5,0,1,8,6,7]⟩ := by
  have hp : [2,3,4,5,0,1,8,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 130865638 2814179579688075508250403 [2,3,4,5,0,1,8,6,7]
  decide +kernel

theorem row5 : RegisteredMap (stage .c0) ⟨130955750,2809452601659924991112995,[0,1,7,2,4,5,6,3,8]⟩ := by
  have hp : [0,1,7,2,4,5,6,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 130955750 2809452601659924991112995 [0,1,7,2,4,5,6,3,8]
  decide +kernel

theorem row6 : RegisteredMap (stage .c0) ⟨131977670,8244891811616130649224995,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 131977670 8244891811616130649224995 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row7 : RegisteredMap (stage .c0) ⟨132184550,2809452601659924991112995,[0,1,2,7,4,5,6,3,8]⟩ := by
  have hp : [0,1,2,7,4,5,6,3,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 3716898485156771 132184550 2809452601659924991112995 [0,1,2,7,4,5,6,3,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check0
