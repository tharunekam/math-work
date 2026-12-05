import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check13
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c13) ⟨34039358406,1192094463611175315614417776173362851,[4,6,0,1,7,2,3,8,9,5]⟩ := by
  have hp : [4,6,0,1,7,2,3,8,9,5].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 34039358406 1192094463611175315614417776173362851 [4,6,0,1,7,2,3,8,9,5]
  decide +kernel

theorem row1 : RegisteredMap (stage .c13) ⟨34040406854,1192084322406373489779205803084590755,[4,6,0,1,7,2,3,8,9,5]⟩ := by
  have hp : [4,6,0,1,7,2,3,8,9,5].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 34040406854 1192084322406373489779205803084590755 [4,6,0,1,7,2,3,8,9,5]
  decide +kernel

theorem row2 : RegisteredMap (stage .c13) ⟨34040406980,1192084322406373489779205803084590755,[4,6,9,1,7,2,3,8,0,5]⟩ := by
  have hp : [4,6,9,1,7,2,3,8,0,5].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 34040406980 1192084322406373489779205803084590755 [4,6,9,1,7,2,3,8,0,5]
  decide +kernel

theorem row3 : RegisteredMap (stage .c13) ⟨57408374734,1228533753233421830776333199022485155,[0,1,9,3,4,5,6,7,2,8]⟩ := by
  have hp : [0,1,9,3,4,5,6,7,2,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 57408374734 1228533753233421830776333199022485155 [0,1,9,3,4,5,6,7,2,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c13) ⟨57429379022,1137714896472488201550907692859780707,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 57429379022 1137714896472488201550907692859780707 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row5 : RegisteredMap (stage .c13) ⟨57678971846,1134817047832511009097060776503144035,[4,5,1,0,7,2,3,9,8,6]⟩ := by
  have hp : [4,5,1,0,7,2,3,9,8,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15309555393735663058483043 57678971846 1134817047832511009097060776503144035 [4,5,1,0,7,2,3,9,8,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check13
