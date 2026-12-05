import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check24
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c24) ⟨45415365817,1134817047213541579750180997759233635,[1,0,2,3,4,5,6,8,9,7]⟩ := by
  have hp : [1,0,2,3,4,5,6,8,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 45415365817 1134817047213541579750180997759233635 [1,0,2,3,4,5,6,8,9,7]
  decide +kernel

theorem row1 : RegisteredMap (stage .c24) ⟨45951188153,1134817047832511009097060776503144035,[1,0,2,7,4,5,6,8,9,3]⟩ := by
  have hp : [1,0,2,7,4,5,6,8,9,3].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 45951188153 1134817047832511009097060776503144035 [1,0,2,7,4,5,6,8,9,3]
  decide +kernel

theorem row2 : RegisteredMap (stage .c24) ⟨45951286459,947339015746503470837558567911550627,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 45951286459 947339015746503470837558567911550627 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row3 : RegisteredMap (stage .c24) ⟨45952171193,1134817047832511009097060776503144035,[1,0,2,7,9,5,6,8,4,3]⟩ := by
  have hp : [1,0,2,7,9,5,6,8,4,3].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 45952171193 1134817047832511009097060776503144035 [1,0,2,7,9,5,6,8,4,3]
  decide +kernel

theorem row4 : RegisteredMap (stage .c24) ⟨48703698089,1192563489072005443947296628425862819,[0,1,2,3,8,4,6,9,5,7]⟩ := by
  have hp : [0,1,2,3,8,4,6,9,5,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 48703698089 1192563489072005443947296628425862819 [0,1,2,3,8,4,6,9,5,7]
  decide +kernel

theorem row5 : RegisteredMap (stage .c24) ⟨55213255833,1192563489072005443947296628425862819,[0,1,2,3,8,6,4,9,5,7]⟩ := by
  have hp : [0,1,2,3,8,6,4,9,5,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295201966911710432261923 55213255833 1192563489072005443947296628425862819 [0,1,2,3,8,6,4,9,5,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check24
