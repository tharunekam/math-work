import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row40 : RegisteredMap (stage .c32) ⟨40460103518,950814800120264502385234662842429027,[2,3,5,6,0,9,1,4,7,8]⟩ := by
  have hp : [2,3,5,6,0,9,1,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 40460103518 950814800120264502385234662842429027 [2,3,5,6,0,9,1,4,7,8]
  decide +kernel

theorem row41 : RegisteredMap (stage .c32) ⟨45415357625,1228997713655666791015021698410589859,[0,1,2,3,4,5,6,9,8,7]⟩ := by
  have hp : [0,1,2,3,4,5,6,9,8,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 45415357625 1228997713655666791015021698410589859 [0,1,2,3,4,5,6,9,8,7]
  decide +kernel

theorem row42 : RegisteredMap (stage .c32) ⟨45616669617,950814800120264502385234662842429027,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 45616669617 950814800120264502385234662842429027 [1,0,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row43 : RegisteredMap (stage .c32) ⟨45616683079,950814800120264502385234662842429027,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 45616683079 950814800120264502385234662842429027 [0,1,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row44 : RegisteredMap (stage .c32) ⟨45616683185,1192094463611175315614417758961004067,[4,5,0,1,7,2,3,9,6,8]⟩ := by
  have hp : [4,5,0,1,7,2,3,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 45616683185 1192094463611175315614417758961004067 [4,5,0,1,7,2,3,9,6,8]
  decide +kernel

theorem row45 : RegisteredMap (stage .c32) ⟨46556193705,950814800120264502385234662842429027,[1,0,2,3,5,4,6,7,9,8]⟩ := by
  have hp : [1,0,2,3,5,4,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46556193705 950814800120264502385234662842429027 [1,0,2,3,5,4,6,7,9,8]
  decide +kernel

theorem row46 : RegisteredMap (stage .c32) ⟨46556206151,950814800120264502385234662842429027,[0,1,2,3,5,4,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46556206151 950814800120264502385234662842429027 [0,1,2,3,5,4,6,7,9,8]
  decide +kernel

theorem row47 : RegisteredMap (stage .c32) ⟨46556206249,1192094463611175315614417758961004067,[4,5,0,1,2,7,3,9,6,8]⟩ := by
  have hp : [4,5,0,1,2,7,3,9,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46556206249 1192094463611175315614417758961004067 [4,5,0,1,2,7,3,9,6,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
