import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row24 : RegisteredMap (stage .c32) ⟨33033870395,950814800120264502385234662842429027,[5,4,1,0,2,3,7,9,6,8]⟩ := by
  have hp : [5,4,1,0,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33033870395 950814800120264502385234662842429027 [5,4,1,0,2,3,7,9,6,8]
  decide +kernel

theorem row25 : RegisteredMap (stage .c32) ⟨33033870521,953410948549531915555485164293058147,[5,6,1,0,2,3,7,9,4,8]⟩ := by
  have hp : [5,6,1,0,2,3,7,9,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33033870521 953410948549531915555485164293058147 [5,6,1,0,2,3,7,9,4,8]
  decide +kernel

theorem row26 : RegisteredMap (stage .c32) ⟨33034853565,953410948549531915555485164293058147,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  have hp : [4,5,0,1,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33034853565 953410948549531915555485164293058147 [4,5,0,1,2,3,7,9,6,8]
  decide +kernel

theorem row27 : RegisteredMap (stage .c32) ⟨33034854073,953410948549531915555485164293058147,[5,4,0,1,2,3,7,9,6,8]⟩ := by
  have hp : [5,4,0,1,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33034854073 953410948549531915555485164293058147 [5,4,0,1,2,3,7,9,6,8]
  decide +kernel

theorem row28 : RegisteredMap (stage .c32) ⟨33034854076,950814800120264502385234662842429027,[5,6,0,1,2,3,7,9,4,8]⟩ := by
  have hp : [5,6,0,1,2,3,7,9,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33034854076 950814800120264502385234662842429027 [5,6,0,1,2,3,7,9,4,8]
  decide +kernel

theorem row29 : RegisteredMap (stage .c32) ⟨33034919870,1192094463611175315614417758961004067,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  have hp : [2,3,4,5,0,1,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33034919870 1192094463611175315614417758961004067 [2,3,4,5,0,1,9,6,7,8]
  decide +kernel

theorem row30 : RegisteredMap (stage .c32) ⟨33068392121,950814800120264502385234662842429027,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  have hp : [4,5,0,1,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33068392121 950814800120264502385234662842429027 [4,5,0,1,2,3,7,9,6,8]
  decide +kernel

theorem row31 : RegisteredMap (stage .c32) ⟨33068407869,950814800120264502385234662842429027,[5,4,0,1,2,3,7,9,6,8]⟩ := by
  have hp : [5,4,0,1,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33068407869 950814800120264502385234662842429027 [5,4,0,1,2,3,7,9,6,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
