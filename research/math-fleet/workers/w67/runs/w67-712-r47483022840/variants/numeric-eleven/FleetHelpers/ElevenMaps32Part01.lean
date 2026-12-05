import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c32) ⟨22044179641,953410948549531915555485164293058147,[5,4,0,9,2,3,7,1,6,8]⟩ := by
  have hp : [5,4,0,9,2,3,7,1,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 22044179641 953410948549531915555485164293058147 [5,4,0,9,2,3,7,1,6,8]
  decide +kernel

theorem row9 : RegisteredMap (stage .c32) ⟨22044179704,950814800120264502385234662842429027,[5,6,0,9,2,3,7,1,4,8]⟩ := by
  have hp : [5,6,0,9,2,3,7,1,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 22044179704 950814800120264502385234662842429027 [5,6,0,9,2,3,7,1,4,8]
  decide +kernel

theorem row10 : RegisteredMap (stage .c32) ⟨29475955654,953410948549531915555485164293058147,[0,9,2,3,5,6,4,7,1,8]⟩ := by
  have hp : [0,9,2,3,5,6,4,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 29475955654 953410948549531915555485164293058147 [0,9,2,3,5,6,4,7,1,8]
  decide +kernel

theorem row11 : RegisteredMap (stage .c32) ⟨29878604999,1192094463611175315614417758961004067,[6,4,0,1,2,7,3,9,5,8]⟩ := by
  have hp : [6,4,0,1,2,7,3,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 29878604999 1192094463611175315614417758961004067 [6,4,0,1,2,7,3,9,5,8]
  decide +kernel

theorem row12 : RegisteredMap (stage .c32) ⟨29878608809,1192094463611175315614417758961004067,[4,6,0,1,2,7,3,9,5,8]⟩ := by
  have hp : [4,6,0,1,2,7,3,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 29878608809 1192094463611175315614417758961004067 [4,6,0,1,2,7,3,9,5,8]
  decide +kernel

theorem row13 : RegisteredMap (stage .c32) ⟨29878608838,950814800120264502385234662842429027,[0,9,2,3,5,4,6,7,1,8]⟩ := by
  have hp : [0,9,2,3,5,4,6,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 29878608838 950814800120264502385234662842429027 [0,9,2,3,5,4,6,7,1,8]
  decide +kernel

theorem row14 : RegisteredMap (stage .c32) ⟨32697178311,1192094463611175315614417758961004067,[6,4,0,1,7,2,3,9,5,8]⟩ := by
  have hp : [6,4,0,1,7,2,3,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 32697178311 1192094463611175315614417758961004067 [6,4,0,1,7,2,3,9,5,8]
  decide +kernel

theorem row15 : RegisteredMap (stage .c32) ⟨32697181105,1192094463611175315614417758961004067,[4,6,0,1,7,2,3,9,5,8]⟩ := by
  have hp : [4,6,0,1,7,2,3,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 32697181105 1192094463611175315614417758961004067 [4,6,0,1,7,2,3,9,5,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
