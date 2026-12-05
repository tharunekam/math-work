import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check17
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c17) ⟨19325134670,1137714896472488201550907692859780707,[8,2,0,7,1,5,9,3,6,4]⟩ := by
  have hp : [8,2,0,7,1,5,9,3,6,4].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3299250415199271208810275 19325134670 1137714896472488201550907692859780707 [8,2,0,7,1,5,9,3,6,4]
  decide +kernel

theorem row1 : RegisteredMap (stage .c17) ⟨64136554318,1192094463611175315614417776173362851,[2,3,4,5,8,0,1,6,9,7]⟩ := by
  have hp : [2,3,4,5,8,0,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3299250415199271208810275 64136554318 1192094463611175315614417776173362851 [2,3,4,5,8,0,1,6,9,7]
  decide +kernel

theorem row2 : RegisteredMap (stage .c17) ⟨64138715974,1228997713662599815307684696289963683,[4,5,0,1,7,2,3,8,9,6]⟩ := by
  have hp : [4,5,0,1,7,2,3,8,9,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3299250415199271208810275 64138715974 1228997713662599815307684696289963683 [4,5,0,1,7,2,3,8,9,6]
  decide +kernel

theorem row3 : RegisteredMap (stage .c17) ⟨64138716049,1192563489072005443947296628425862819,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3299250415199271208810275 64138716049 1192563489072005443947296628425862819 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row4 : RegisteredMap (stage .c17) ⟨64138725447,1192563489072005443947296628425862819,[1,0,2,3,4,8,6,7,5,9]⟩ := by
  have hp : [1,0,2,3,4,8,6,7,5,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 3299250415199271208810275 64138725447 1192563489072005443947296628425862819 [1,0,2,3,4,8,6,7,5,9]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check17
