import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row64 : RegisteredMap (stage .c32) ⟨49033031518,950814800120264502385234662842429027,[2,3,4,5,0,9,1,6,7,8]⟩ := by
  have hp : [2,3,4,5,0,9,1,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 49033031518 950814800120264502385234662842429027 [2,3,4,5,0,9,1,6,7,8]
  decide +kernel

theorem row65 : RegisteredMap (stage .c32) ⟨49041157982,950814800120264502385234662842429027,[2,3,5,4,0,9,1,6,7,8]⟩ := by
  have hp : [2,3,5,4,0,9,1,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 49041157982 950814800120264502385234662842429027 [2,3,5,4,0,9,1,6,7,8]
  decide +kernel

theorem row66 : RegisteredMap (stage .c32) ⟨49041420126,953410948549531915555485164293058147,[2,3,5,6,0,9,1,4,7,8]⟩ := by
  have hp : [2,3,5,6,0,9,1,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 49041420126 953410948549531915555485164293058147 [2,3,5,6,0,9,1,4,7,8]
  decide +kernel

theorem row67 : RegisteredMap (stage .c32) ⟨52873081702,1192094463611175315614417758961004067,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 52873081702 1192094463611175315614417758961004067 [0,1,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row68 : RegisteredMap (stage .c32) ⟨53269411694,953410948549531915555485164293058147,[2,3,4,5,0,1,9,6,7,8]⟩ := by
  have hp : [2,3,4,5,0,1,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 53269411694 953410948549531915555485164293058147 [2,3,4,5,0,1,9,6,7,8]
  decide +kernel

theorem row69 : RegisteredMap (stage .c32) ⟨53273474926,953410948549531915555485164293058147,[2,3,5,4,0,1,9,6,7,8]⟩ := by
  have hp : [2,3,5,4,0,1,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 53273474926 953410948549531915555485164293058147 [2,3,5,4,0,1,9,6,7,8]
  decide +kernel

theorem row70 : RegisteredMap (stage .c32) ⟨53273573230,950814800120264502385234662842429027,[2,3,5,6,0,1,9,4,7,8]⟩ := by
  have hp : [2,3,5,6,0,1,9,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 53273573230 950814800120264502385234662842429027 [2,3,5,6,0,1,9,4,7,8]
  decide +kernel

theorem row71 : RegisteredMap (stage .c32) ⟨55271699302,1228997713655666791015021698410589859,[2,3,4,5,0,1,8,6,9,7]⟩ := by
  have hp : [2,3,4,5,0,1,8,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 55271699302 1228997713655666791015021698410589859 [2,3,4,5,0,1,8,6,9,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
