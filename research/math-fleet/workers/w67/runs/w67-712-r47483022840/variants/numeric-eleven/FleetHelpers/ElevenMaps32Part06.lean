import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row48 : RegisteredMap (stage .c32) ⟨46623302553,950814800120264502385234662842429027,[1,0,2,3,5,6,4,7,9,8]⟩ := by
  have hp : [1,0,2,3,5,6,4,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46623302553 950814800120264502385234662842429027 [1,0,2,3,5,6,4,7,9,8]
  decide +kernel

theorem row49 : RegisteredMap (stage .c32) ⟨46623312967,950814800120264502385234662842429027,[0,1,2,3,5,6,4,7,9,8]⟩ := by
  have hp : [0,1,2,3,5,6,4,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46623312967 950814800120264502385234662842429027 [0,1,2,3,5,6,4,7,9,8]
  decide +kernel

theorem row50 : RegisteredMap (stage .c32) ⟨46623313049,1192094463611175315614417758961004067,[4,5,0,1,2,3,7,9,6,8]⟩ := by
  have hp : [4,5,0,1,2,3,7,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46623313049 1192094463611175315614417758961004067 [4,5,0,1,2,3,7,9,6,8]
  decide +kernel

theorem row51 : RegisteredMap (stage .c32) ⟨46690411334,658007160032504233432924976419942051,[9,2,4,5,0,1,8,6,3,7]⟩ := by
  have hp : [9,2,4,5,0,1,8,6,3,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690411334 658007160032504233432924976419942051 [9,2,4,5,0,1,8,6,3,7]
  decide +kernel

theorem row52 : RegisteredMap (stage .c32) ⟨46690411401,953410948549531915555485164293058147,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690411401 953410948549531915555485164293058147 [1,0,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row53 : RegisteredMap (stage .c32) ⟨46690411409,953410948549531915555485164293058147,[1,0,2,3,5,4,6,7,9,8]⟩ := by
  have hp : [1,0,2,3,5,4,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690411409 953410948549531915555485164293058147 [1,0,2,3,5,4,6,7,9,8]
  decide +kernel

theorem row54 : RegisteredMap (stage .c32) ⟨46690411425,953410948549531915555485164293058147,[1,0,2,3,5,6,4,7,9,8]⟩ := by
  have hp : [1,0,2,3,5,6,4,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690411425 953410948549531915555485164293058147 [1,0,2,3,5,6,4,7,9,8]
  decide +kernel

theorem row55 : RegisteredMap (stage .c32) ⟨46690419783,953410948549531915555485164293058147,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690419783 953410948549531915555485164293058147 [0,1,2,3,4,5,6,7,9,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
