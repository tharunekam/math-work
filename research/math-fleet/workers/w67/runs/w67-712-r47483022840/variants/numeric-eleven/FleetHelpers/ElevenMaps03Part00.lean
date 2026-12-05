import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check3
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c3) ⟨116868566,3299250415199271208810275,[5,6,0,1,2,7,3,8,4]⟩ := by
  have hp : [5,6,0,1,2,7,3,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 116868566 3299250415199271208810275 [5,6,0,1,2,7,3,8,4]
  decide +kernel

theorem row1 : RegisteredMap (stage .c3) ⟨183421414,3299250415199271208810275,[5,6,0,1,2,3,7,8,4]⟩ := by
  have hp : [5,6,0,1,2,3,7,8,4].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 183421414 3299250415199271208810275 [5,6,0,1,2,3,7,8,4]
  decide +kernel

theorem row2 : RegisteredMap (stage .c3) ⟨216165878,16295201966911710432261923,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 216165878 16295201966911710432261923 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row3 : RegisteredMap (stage .c3) ⟨216411638,16295201966911710432261923,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 216411638 16295201966911710432261923 [0,1,3,2,4,5,6,7,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c3) ⟨216419830,16295349531857100853933859,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 216419830 16295349531857100853933859 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c3) ⟨220061241,17916298368255803648833379,[1,0,2,3,4,5,6,8,7]⟩ := by
  have hp : [1,0,2,3,4,5,6,8,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 220061241 17916298368255803648833379 [1,0,2,3,4,5,6,8,7]
  decide +kernel

theorem row6 : RegisteredMap (stage .c3) ⟨220085819,16518481213350292192294755,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 220085819 16518481213350292192294755 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row7 : RegisteredMap (stage .c3) ⟨220331581,16518481213350292192294755,[0,1,3,2,4,5,6,7,8]⟩ := by
  have hp : [0,1,3,2,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 66767238002621347 220331581 16518481213350292192294755 [0,1,3,2,4,5,6,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check3
