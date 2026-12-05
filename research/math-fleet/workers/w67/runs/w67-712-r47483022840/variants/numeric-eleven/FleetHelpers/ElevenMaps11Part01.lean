import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check11
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c11) ⟨55282234214,1192094463611175315614417776173362851,[1,0,2,7,4,5,6,3,9,8]⟩ := by
  have hp : [1,0,2,7,4,5,6,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 55282234214 1192094463611175315614417776173362851 [1,0,2,7,4,5,6,3,9,8]
  decide +kernel

theorem row9 : RegisteredMap (stage .c11) ⟨56087935862,1134817047213541579750180997759233635,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56087935862 1134817047213541579750180997759233635 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row10 : RegisteredMap (stage .c11) ⟨56089967478,1134817047213541579750180997759233635,[0,1,3,2,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56089967478 1134817047213541579750180997759233635 [0,1,3,2,4,5,6,7,8,9]
  decide +kernel

theorem row11 : RegisteredMap (stage .c11) ⟨56090000246,1134817047832511009097060776503144035,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56090000246 1134817047832511009097060776503144035 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row12 : RegisteredMap (stage .c11) ⟨56341625718,1134817047832511009097060776503144035,[0,1,7,2,4,5,6,3,8,9]⟩ := by
  have hp : [0,1,7,2,4,5,6,3,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56341625718 1134817047832511009097060776503144035 [0,1,7,2,4,5,6,3,8,9]
  decide +kernel

theorem row13 : RegisteredMap (stage .c11) ⟨56355847030,1134817047832511009097060776503144035,[0,1,2,7,4,5,6,3,8,9]⟩ := by
  have hp : [0,1,2,7,4,5,6,3,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56355847030 1134817047832511009097060776503144035 [0,1,2,7,4,5,6,3,8,9]
  decide +kernel

theorem row14 : RegisteredMap (stage .c11) ⟨56356305782,1134817047213541579750180997759233635,[0,1,3,7,4,5,6,2,8,9]⟩ := by
  have hp : [0,1,3,7,4,5,6,2,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 56356305782 1134817047213541579750180997759233635 [0,1,3,7,4,5,6,2,8,9]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check11
