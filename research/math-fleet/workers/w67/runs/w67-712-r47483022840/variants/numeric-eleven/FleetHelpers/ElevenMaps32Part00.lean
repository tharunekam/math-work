import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c32) ⟨12832957382,953410948549531915555485164293058147,[0,9,2,3,4,5,6,7,1,8]⟩ := by
  have hp : [0,9,2,3,4,5,6,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 12832957382 953410948549531915555485164293058147 [0,9,2,3,4,5,6,7,1,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c32) ⟨16591053766,953410948549531915555485164293058147,[0,9,2,3,5,4,6,7,1,8]⟩ := by
  have hp : [0,9,2,3,5,4,6,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 16591053766 953410948549531915555485164293058147 [0,9,2,3,5,4,6,7,1,8]
  decide +kernel

theorem row2 : RegisteredMap (stage .c32) ⟨17060809927,1192094463611175315614417758961004067,[6,4,0,1,2,3,7,9,5,8]⟩ := by
  have hp : [6,4,0,1,2,3,7,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 17060809927 1192094463611175315614417758961004067 [6,4,0,1,2,3,7,9,5,8]
  decide +kernel

theorem row3 : RegisteredMap (stage .c32) ⟨17060815769,1192094463611175315614417758961004067,[4,6,0,1,2,3,7,9,5,8]⟩ := by
  have hp : [4,6,0,1,2,3,7,9,5,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 17060815769 1192094463611175315614417758961004067 [4,6,0,1,2,3,7,9,5,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c32) ⟨17060815814,950814800120264502385234662842429027,[0,9,2,3,5,6,4,7,1,8]⟩ := by
  have hp : [0,9,2,3,5,6,4,7,1,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 17060815814 950814800120264502385234662842429027 [0,9,2,3,5,6,4,7,1,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c32) ⟨22029532924,1192094463611175315614417758961004067,[2,3,6,4,0,1,9,5,7,8]⟩ := by
  have hp : [2,3,6,4,0,1,9,5,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 22029532924 1192094463611175315614417758961004067 [2,3,6,4,0,1,9,5,7,8]
  decide +kernel

theorem row6 : RegisteredMap (stage .c32) ⟨22043753978,1192094463611175315614417758961004067,[2,3,4,6,0,1,9,5,7,8]⟩ := by
  have hp : [2,3,4,6,0,1,9,5,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 22043753978 1192094463611175315614417758961004067 [2,3,4,6,0,1,9,5,7,8]
  decide +kernel

theorem row7 : RegisteredMap (stage .c32) ⟨22044171513,953410948549531915555485164293058147,[4,5,0,9,2,3,7,1,6,8]⟩ := by
  have hp : [4,5,0,9,2,3,7,1,6,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 22044171513 953410948549531915555485164293058147 [4,5,0,9,2,3,7,1,6,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
