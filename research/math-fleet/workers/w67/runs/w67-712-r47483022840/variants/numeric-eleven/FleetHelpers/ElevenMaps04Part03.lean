import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row24 : RegisteredMap (stage .c4) ⟨251578786,15309555393735663058483043,[5,4,1,7,8,3,0,2,6]⟩ := by
  have hp : [5,4,1,7,8,3,0,2,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578786 15309555393735663058483043 [5,4,1,7,8,3,0,2,6]
  decide +kernel

theorem row25 : RegisteredMap (stage .c4) ⟨251578817,17502505297259290625436499,[3,2,5,4,8,1,7,0,6]⟩ := by
  have hp : [3,2,5,4,8,1,7,0,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578817 17502505297259290625436499 [3,2,5,4,8,1,7,0,6]
  decide +kernel

theorem row26 : RegisteredMap (stage .c4) ⟨251578824,1189537791515338826774307,[5,8,4,2,0,7,3,1,6]⟩ := by
  have hp : [5,8,4,2,0,7,3,1,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251578824 1189537791515338826774307 [5,8,4,2,0,7,3,1,6]
  decide +kernel

theorem row27 : RegisteredMap (stage .c4) ⟨251580935,12671524385283643586505555,[5,4,1,0,3,2,8,6,7]⟩ := by
  have hp : [5,4,1,0,3,2,8,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251580935 12671524385283643586505555 [5,4,1,0,3,2,8,6,7]
  decide +kernel

theorem row28 : RegisteredMap (stage .c4) ⟨251580963,12671524385283643586505555,[5,4,1,8,3,2,0,6,7]⟩ := by
  have hp : [5,4,1,8,3,2,0,6,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251580963 12671524385283643586505555 [5,4,1,8,3,2,0,6,7]
  decide +kernel

theorem row29 : RegisteredMap (stage .c4) ⟨251581001,3607389430375303003174691,[0,7,8,5,2,4,6,3,1]⟩ := by
  have hp : [0,7,8,5,2,4,6,3,1].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251581001 3607389430375303003174691 [0,7,8,5,2,4,6,3,1]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
