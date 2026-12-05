import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check25
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c25) ⟨45415365817,1134817047832511009097060776503144035,[1,0,2,3,4,5,6,8,9,7]⟩ := by
  have hp : [1,0,2,3,4,5,6,8,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295349531857100853933859 45415365817 1134817047832511009097060776503144035 [1,0,2,3,4,5,6,8,9,7]
  decide +kernel

theorem row1 : RegisteredMap (stage .c25) ⟨48703698089,1228533753233421830776333199022485155,[9,3,5,6,0,8,1,2,7,4]⟩ := by
  have hp : [9,3,5,6,0,8,1,2,7,4].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295349531857100853933859 48703698089 1228533753233421830776333199022485155 [9,3,5,6,0,8,1,2,7,4]
  decide +kernel

theorem row2 : RegisteredMap (stage .c25) ⟨55213255833,1228533753233421830776333199022485155,[9,3,5,6,0,1,8,2,7,4]⟩ := by
  have hp : [9,3,5,6,0,1,8,2,7,4].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16295349531857100853933859 55213255833 1228533753233421830776333199022485155 [9,3,5,6,0,1,8,2,7,4]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check25
