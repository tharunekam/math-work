import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row56 : RegisteredMap (stage .c32) ⟨46690420807,953410948549531915555485164293058147,[0,1,2,3,5,4,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690420807 953410948549531915555485164293058147 [0,1,2,3,5,4,6,7,9,8]
  decide +kernel

theorem row57 : RegisteredMap (stage .c32) ⟨46690422855,953410948549531915555485164293058147,[0,1,2,3,5,6,4,7,9,8]⟩ := by
  have hp : [0,1,2,3,5,6,4,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46690422855 953410948549531915555485164293058147 [0,1,2,3,5,6,4,7,9,8]
  decide +kernel

theorem row58 : RegisteredMap (stage .c32) ⟨46956685134,1228997713655666791015021698410589859,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  have hp : [2,3,4,5,8,0,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46956685134 1228997713655666791015021698410589859 [2,3,4,5,8,0,1,6,9,7]
  decide +kernel

theorem row59 : RegisteredMap (stage .c32) ⟨46956848974,1192094463611175315614417758961004067,[0,1,7,2,6,4,5,3,9,8]⟩ := by
  have hp : [0,1,7,2,6,4,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46956848974 1192094463611175315614417758961004067 [0,1,7,2,6,4,5,3,9,8]
  decide +kernel

theorem row60 : RegisteredMap (stage .c32) ⟨46960912206,1192094463611175315614417758961004067,[0,1,2,7,6,4,5,3,9,8]⟩ := by
  have hp : [0,1,2,7,6,4,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 46960912206 1192094463611175315614417758961004067 [0,1,2,7,6,4,5,3,9,8]
  decide +kernel

theorem row61 : RegisteredMap (stage .c32) ⟨48833571670,1228997713655666791015021698410589859,[2,3,4,5,0,8,1,6,9,7]⟩ := by
  have hp : [2,3,4,5,0,8,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 48833571670 1228997713655666791015021698410589859 [2,3,4,5,0,8,1,6,9,7]
  decide +kernel

theorem row62 : RegisteredMap (stage .c32) ⟨48833801046,1192094463611175315614417758961004067,[0,1,7,2,4,6,5,3,9,8]⟩ := by
  have hp : [0,1,7,2,4,6,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 48833801046 1192094463611175315614417758961004067 [0,1,7,2,4,6,5,3,9,8]
  decide +kernel

theorem row63 : RegisteredMap (stage .c32) ⟨48839895894,1192094463611175315614417758961004067,[0,1,2,7,4,6,5,3,9,8]⟩ := by
  have hp : [0,1,2,7,4,6,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 48839895894 1192094463611175315614417758961004067 [0,1,2,7,4,6,5,3,9,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
