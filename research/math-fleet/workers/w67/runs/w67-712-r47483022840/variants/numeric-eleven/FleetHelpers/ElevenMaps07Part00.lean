import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check7
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c7) ⟨67392462009,1228997713655666791015021698410589859,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67392462009 1228997713655666791015021698410589859 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row1 : RegisteredMap (stage .c7) ⟨67392560315,1228997713662599815307684696289963683,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67392560315 1228997713662599815307684696289963683 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row2 : RegisteredMap (stage .c7) ⟨67392560569,1228997713662599815307684696289963683,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67392560569 1228997713662599815307684696289963683 [1,0,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row3 : RegisteredMap (stage .c7) ⟨67392560570,1228997713662599815307689094336474659,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67392560570 1228997713662599815307689094336474659 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row4 : RegisteredMap (stage .c7) ⟨67394591933,1228997713662599815307684696289963683,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67394591933 1228997713662599815307684696289963683 [0,1,3,2,4,5,6,7,8,9]
  decide +kernel

theorem row5 : RegisteredMap (stage .c7) ⟨67394592441,1228997713662599815307684696289963683,[1,0,3,2,4,5,6,7,8,9]⟩ := by
  have hp : [1,0,3,2,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67394592441 1228997713662599815307684696289963683 [1,0,3,2,4,5,6,7,8,9]
  decide +kernel

theorem row6 : RegisteredMap (stage .c7) ⟨67394592444,1228997713662599815307689094336474659,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67394592444 1228997713662599815307689094336474659 [0,1,3,2,4,5,6,7,8,9]
  decide +kernel

theorem row7 : RegisteredMap (stage .c7) ⟨67394658238,1228997940824597024175251013303528995,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2814179579688075508250403 67394658238 1228997940824597024175251013303528995 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check7
