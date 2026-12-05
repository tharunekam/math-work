import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check6
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c6) ⟨63803171737,1192084322406373489779205803084590755,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63803171737 1192084322406373489779205803084590755 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row1 : RegisteredMap (stage .c6) ⟨63803182151,1192084322406373489779205803084590755,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63803182151 1192084322406373489779205803084590755 [1,0,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row2 : RegisteredMap (stage .c6) ⟨63803182233,1192084322406373494543728335819353763,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63803182233 1192084322406373494543728335819353763 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row3 : RegisteredMap (stage .c6) ⟨63870280518,1192094463611175315614417758961004067,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63870280518 1192094463611175315614417758961004067 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row4 : RegisteredMap (stage .c6) ⟨63870280585,1192094463611175315614417776173362851,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63870280585 1192094463611175315614417776173362851 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row5 : RegisteredMap (stage .c6) ⟨63870280593,1192094463611175315614417776173362851,[0,1,2,3,5,4,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,5,4,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63870280593 1192094463611175315614417776173362851 [0,1,2,3,5,4,6,7,8,9]
  decide +kernel

theorem row6 : RegisteredMap (stage .c6) ⟨63870288967,1192094463611175315614417776173362851,[1,0,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63870288967 1192094463611175315614417776173362851 [1,0,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row7 : RegisteredMap (stage .c6) ⟨63870289991,1192094463611175315614417776173362851,[1,0,2,3,5,4,6,7,8,9]⟩ := by
  have hp : [1,0,2,3,5,4,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 2809452601659924991112995 63870289991 1192094463611175315614417776173362851 [1,0,2,3,5,4,6,7,8,9]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check6
