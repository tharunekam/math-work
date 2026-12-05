import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row16 : RegisteredMap (stage .c32) ⟨32697181126,950814800120264502385234662842429027,[0,9,2,3,4,5,6,7,1,8]⟩ := by
  have hp : [0,9,2,3,4,5,6,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 32697181126 950814800120264502385234662842429027 [0,9,2,3,4,5,6,7,1,8]
  decide +kernel

theorem row17 : RegisteredMap (stage .c32) ⟨33032723641,658007160032504233432924976419942051,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032723641 658007160032504233432924976419942051 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row18 : RegisteredMap (stage .c32) ⟨33032723655,1228997713655666791015021698410589859,[8,0,2,3,4,5,6,9,1,7]⟩ := by
  have hp : [8,0,2,3,4,5,6,9,1,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032723655 1228997713655666791015021698410589859 [8,0,2,3,4,5,6,9,1,7]
  decide +kernel

theorem row19 : RegisteredMap (stage .c32) ⟨33032725433,1228997713655666791015021698410589859,[0,8,2,3,4,5,6,9,1,7]⟩ := by
  have hp : [0,8,2,3,4,5,6,9,1,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032725433 1228997713655666791015021698410589859 [0,8,2,3,4,5,6,9,1,7]
  decide +kernel

theorem row20 : RegisteredMap (stage .c32) ⟨33032821947,953410948549531915555485164293058147,[4,5,1,0,2,3,7,9,6,8]⟩ := by
  have hp : [4,5,1,0,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032821947 953410948549531915555485164293058147 [4,5,1,0,2,3,7,9,6,8]
  decide +kernel

theorem row21 : RegisteredMap (stage .c32) ⟨33032822201,953410948549531915555485164293058147,[5,4,1,0,2,3,7,9,6,8]⟩ := by
  have hp : [5,4,1,0,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032822201 953410948549531915555485164293058147 [5,4,1,0,2,3,7,9,6,8]
  decide +kernel

theorem row22 : RegisteredMap (stage .c32) ⟨33032822202,950814800120264502385234662842429027,[5,6,1,0,2,3,7,9,4,8]⟩ := by
  have hp : [5,6,1,0,2,3,7,9,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33032822202 950814800120264502385234662842429027 [5,6,1,0,2,3,7,9,4,8]
  decide +kernel

theorem row23 : RegisteredMap (stage .c32) ⟨33033854393,950814800120264502385234662842429027,[4,5,1,0,2,3,7,9,6,8]⟩ := by
  have hp : [4,5,1,0,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33033854393 950814800120264502385234662842429027 [4,5,1,0,2,3,7,9,6,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
