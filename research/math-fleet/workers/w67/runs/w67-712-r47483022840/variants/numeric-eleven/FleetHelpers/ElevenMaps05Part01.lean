import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check5
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c5) ⟨183421414,16295349531857100853933859,[4,5,1,0,2,3,7,8,6]⟩ := by
  have hp : [4,5,1,0,2,3,7,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 183421414 16295349531857100853933859 [4,5,1,0,2,3,7,8,6]
  decide +kernel

theorem row9 : RegisteredMap (stage .c5) ⟨183445990,3299250415199271208810275,[2,4,7,0,8,5,1,3,6]⟩ := by
  have hp : [2,4,7,0,8,5,1,3,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 183445990 3299250415199271208810275 [2,4,7,0,8,5,1,3,6]
  decide +kernel

theorem row10 : RegisteredMap (stage .c5) ⟨191572910,12671524385283643586505555,[0,1,2,3,5,7,6,8,4]⟩ := by
  have hp : [0,1,2,3,5,7,6,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 191572910 12671524385283643586505555 [0,1,2,3,5,7,6,8,4]
  decide +kernel

theorem row11 : RegisteredMap (stage .c5) ⟨191572966,3602665920347422178866979,[2,4,7,0,8,6,1,3,5]⟩ := by
  have hp : [2,4,7,0,8,6,1,3,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 191572966 3602665920347422178866979 [2,4,7,0,8,6,1,3,5]
  decide +kernel

theorem row12 : RegisteredMap (stage .c5) ⟨216477110,12671524385283643586505555,[0,1,2,3,7,5,6,8,4]⟩ := by
  have hp : [0,1,2,3,7,5,6,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 216477110 12671524385283643586505555 [0,1,2,3,7,5,6,8,4]
  decide +kernel

theorem row13 : RegisteredMap (stage .c5) ⟨216477158,3602665920347422178866979,[2,4,7,0,6,8,1,3,5]⟩ := by
  have hp : [2,4,7,0,6,8,1,3,5].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 216477158 3602665920347422178866979 [2,4,7,0,6,8,1,3,5]
  decide +kernel

theorem row14 : RegisteredMap (stage .c5) ⟨220409790,15309555393735663058483043,[0,1,3,8,5,6,2,7,4]⟩ := by
  have hp : [0,1,3,8,5,6,2,7,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 220409790 15309555393735663058483043 [0,1,3,8,5,6,2,7,4]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check5
