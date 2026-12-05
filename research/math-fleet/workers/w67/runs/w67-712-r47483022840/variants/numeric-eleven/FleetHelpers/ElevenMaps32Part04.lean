import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check32
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row32 : RegisteredMap (stage .c32) ⟨33068407993,953410948549531915555485164293058147,[5,6,0,1,2,3,7,9,4,8]⟩ := by
  have hp : [5,6,0,1,2,3,7,9,4,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33068407993 953410948549531915555485164293058147 [5,6,0,1,2,3,7,9,4,8]
  decide +kernel

theorem row33 : RegisteredMap (stage .c32) ⟨33069506366,1228997713655666791015021698410589859,[4,5,0,1,9,2,3,8,6,7]⟩ := by
  have hp : [4,5,0,1,9,2,3,8,6,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33069506366 1228997713655666791015021698410589859 [4,5,0,1,9,2,3,8,6,7]
  decide +kernel

theorem row34 : RegisteredMap (stage .c32) ⟨33069506489,1192094463611175315614417758961004067,[7,2,4,5,0,1,9,6,3,8]⟩ := by
  have hp : [7,2,4,5,0,1,9,6,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33069506489 1192094463611175315614417758961004067 [7,2,4,5,0,1,9,6,3,8]
  decide +kernel

theorem row35 : RegisteredMap (stage .c32) ⟨33069521983,1192094463611175315614417758961004067,[2,7,4,5,0,1,9,6,3,8]⟩ := by
  have hp : [2,7,4,5,0,1,9,6,3,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 33069521983 1192094463611175315614417758961004067 [2,7,4,5,0,1,9,6,3,8]
  decide +kernel

theorem row36 : RegisteredMap (stage .c32) ⟨36236568398,1192094463611175315614417758961004067,[0,1,2,3,6,4,5,7,9,8]⟩ := by
  have hp : [0,1,2,3,6,4,5,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 36236568398 1192094463611175315614417758961004067 [0,1,2,3,6,4,5,7,9,8]
  decide +kernel

theorem row37 : RegisteredMap (stage .c32) ⟨39992503126,1192094463611175315614417758961004067,[0,1,2,3,4,6,5,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,6,5,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 39992503126 1192094463611175315614417758961004067 [0,1,2,3,4,6,5,7,9,8]
  decide +kernel

theorem row38 : RegisteredMap (stage .c32) ⟨40451747678,953410948549531915555485164293058147,[2,3,4,5,0,9,1,6,7,8]⟩ := by
  have hp : [2,3,4,5,0,9,1,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 40451747678 953410948549531915555485164293058147 [2,3,4,5,0,9,1,6,7,8]
  decide +kernel

theorem row39 : RegisteredMap (stage .c32) ⟨40459874142,953410948549531915555485164293058147,[2,3,5,4,0,9,1,6,7,8]⟩ := by
  have hp : [2,3,5,4,0,9,1,6,7,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368533164046874403 40459874142 953410948549531915555485164293058147 [2,3,5,4,0,9,1,6,7,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check32
