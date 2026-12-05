import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row80 : RegisteredMap (stage .c32) ⟨56341609334,950814800120264502385234662842429027,[2,3,4,5,1,0,9,6,7,8]⟩ := by
  have hp : [2,3,4,5,1,0,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56341609334 950814800120264502385234662842429027 [2,3,4,5,1,0,9,6,7,8]
  decide +kernel

theorem row81 : RegisteredMap (stage .c32) ⟨56355830646,950814800120264502385234662842429027,[2,3,5,4,1,0,9,6,7,8]⟩ := by
  have hp : [2,3,5,4,1,0,9,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56355830646 950814800120264502385234662842429027 [2,3,5,4,1,0,9,6,7,8]
  decide +kernel

theorem row82 : RegisteredMap (stage .c32) ⟨56356289398,953410948549531915555485164293058147,[2,3,5,6,1,0,9,4,7,8]⟩ := by
  have hp : [2,3,5,6,1,0,9,4,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56356289398 953410948549531915555485164293058147 [2,3,5,6,1,0,9,4,7,8]
  decide +kernel

theorem row83 : RegisteredMap (stage .c32) ⟨56403901625,950814800120264502385234662842429027,[4,5,0,9,2,3,7,1,6,8]⟩ := by
  have hp : [4,5,0,9,2,3,7,1,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56403901625 950814800120264502385234662842429027 [4,5,0,9,2,3,7,1,6,8]
  decide +kernel

theorem row84 : RegisteredMap (stage .c32) ⟨56403909753,950814800120264502385234662842429027,[5,4,0,9,2,3,7,1,6,8]⟩ := by
  have hp : [5,4,0,9,2,3,7,1,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56403909753 950814800120264502385234662842429027 [5,4,0,9,2,3,7,1,6,8]
  decide +kernel

theorem row85 : RegisteredMap (stage .c32) ⟨56403909817,953410948549531915555485164293058147,[5,6,0,9,2,3,7,1,4,8]⟩ := by
  have hp : [5,6,0,9,2,3,7,1,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56403909817 953410948549531915555485164293058147 [5,6,0,9,2,3,7,1,4,8]
  decide +kernel

theorem row86 : RegisteredMap (stage .c32) ⟨56404524410,1228997713655666791015021698410589859,[4,5,0,8,9,2,3,1,6,7]⟩ := by
  have hp : [4,5,0,8,9,2,3,1,6,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56404524410 1228997713655666791015021698410589859 [4,5,0,8,9,2,3,1,6,7]
  decide +kernel

theorem row87 : RegisteredMap (stage .c32) ⟨56404524473,1192094463611175315614417758961004067,[7,2,4,6,0,1,9,5,3,8]⟩ := by
  have hp : [7,2,4,6,0,1,9,5,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56404524473 1192094463611175315614417758961004067 [7,2,4,6,0,1,9,5,3,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
