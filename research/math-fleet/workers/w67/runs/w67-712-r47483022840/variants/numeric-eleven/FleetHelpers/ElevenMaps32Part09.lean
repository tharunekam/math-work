import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row72 : RegisteredMap (stage .c32) ⟨55272059750,1192094463611175315614417758961004067,[0,1,7,2,4,5,6,3,9,8]⟩ := by
  have hp : [0,1,7,2,4,5,6,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55272059750 1192094463611175315614417758961004067 [0,1,7,2,4,5,6,3,9,8]
  decide +kernel

theorem row73 : RegisteredMap (stage .c32) ⟨55282217830,1192094463611175315614417758961004067,[0,1,2,7,4,5,6,3,9,8]⟩ := by
  have hp : [0,1,2,7,4,5,6,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55282217830 1192094463611175315614417758961004067 [0,1,2,7,4,5,6,3,9,8]
  decide +kernel

theorem row74 : RegisteredMap (stage .c32) ⟨55404181358,950814800120264502385234662842429027,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  have hp : [2,3,4,5,0,1,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55404181358 950814800120264502385234662842429027 [2,3,4,5,0,1,9,6,7,8]
  decide +kernel

theorem row75 : RegisteredMap (stage .c32) ⟨55416371054,950814800120264502385234662842429027,[2,3,5,4,0,1,9,6,7,8]⟩ := by
  have hp : [2,3,5,4,0,1,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55416371054 950814800120264502385234662842429027 [2,3,5,4,0,1,9,6,7,8]
  decide +kernel

theorem row76 : RegisteredMap (stage .c32) ⟨55416764270,953410948549531915555485164293058147,[2,3,5,6,0,1,9,4,7,8]⟩ := by
  have hp : [2,3,5,6,0,1,9,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55416764270 953410948549531915555485164293058147 [2,3,5,6,0,1,9,4,7,8]
  decide +kernel

theorem row77 : RegisteredMap (stage .c32) ⟨56087919478,953410948549531915555485164293058147,[2,3,4,5,1,0,9,6,7,8]⟩ := by
  have hp : [2,3,4,5,1,0,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56087919478 953410948549531915555485164293058147 [2,3,4,5,1,0,9,6,7,8]
  decide +kernel

theorem row78 : RegisteredMap (stage .c32) ⟨56089951094,953410948549531915555485164293058147,[2,3,5,4,1,0,9,6,7,8]⟩ := by
  have hp : [2,3,5,4,1,0,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56089951094 953410948549531915555485164293058147 [2,3,5,4,1,0,9,6,7,8]
  decide +kernel

theorem row79 : RegisteredMap (stage .c32) ⟨56089983862,950814800120264502385234662842429027,[2,3,5,6,1,0,9,4,7,8]⟩ := by
  have hp : [2,3,5,6,1,0,9,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56089983862 950814800120264502385234662842429027 [2,3,5,6,1,0,9,4,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
