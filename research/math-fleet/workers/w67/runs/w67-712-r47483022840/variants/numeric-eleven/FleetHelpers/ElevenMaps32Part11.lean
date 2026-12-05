import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row88 : RegisteredMap (stage .c32) ⟨56404532347,1192094463611175315614417758961004067,[2,7,4,6,0,1,9,5,3,8]⟩ := by
  have hp : [2,7,4,6,0,1,9,5,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56404532347 1192094463611175315614417758961004067 [2,7,4,6,0,1,9,5,3,8]
  decide +kernel

theorem row89 : RegisteredMap (stage .c32) ⟨56422809212,1228997713655666791015021698410589859,[4,5,8,0,9,2,3,1,6,7]⟩ := by
  have hp : [4,5,8,0,9,2,3,1,6,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56422809212 1228997713655666791015021698410589859 [4,5,8,0,9,2,3,1,6,7]
  decide +kernel

theorem row90 : RegisteredMap (stage .c32) ⟨56422809273,1192094463611175315614417758961004067,[7,2,6,4,0,1,9,5,3,8]⟩ := by
  have hp : [7,2,6,4,0,1,9,5,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56422809273 1192094463611175315614417758961004067 [7,2,6,4,0,1,9,5,3,8]
  decide +kernel

theorem row91 : RegisteredMap (stage .c32) ⟨56422816893,1192094463611175315614417758961004067,[2,7,6,4,0,1,9,5,3,8]⟩ := by
  have hp : [2,7,6,4,0,1,9,5,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56422816893 1192094463611175315614417758961004067 [2,7,6,4,0,1,9,5,3,8]
  decide +kernel

theorem row92 : RegisteredMap (stage .c32) ⟨56423399294,658007160032504233432924976419942051,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  have hp : [4,5,0,1,9,2,3,8,6,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 56423399294 658007160032504233432924976419942051 [4,5,0,1,9,2,3,8,6,7]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
