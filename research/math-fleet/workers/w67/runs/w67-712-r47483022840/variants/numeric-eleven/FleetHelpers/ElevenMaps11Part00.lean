import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check11
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c11) ⟨39992519510,1192094463611175315614417776173362851,[1,0,2,3,4,6,5,7,9,8]⟩ := by
  have hp : [1,0,2,3,4,6,5,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 39992519510 1192094463611175315614417776173362851 [1,0,2,3,4,6,5,7,9,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c11) ⟨46690427718,953410948549531915555485164293058147,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 46690427718 953410948549531915555485164293058147 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row2 : RegisteredMap (stage .c11) ⟨48833588054,1228997713662599815307684696289963683,[3,2,4,5,0,8,1,6,9,7]⟩ := by
  have hp : [3,2,4,5,0,8,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 48833588054 1228997713662599815307684696289963683 [3,2,4,5,0,8,1,6,9,7]
  decide +kernel

theorem row3 : RegisteredMap (stage .c11) ⟨48833817430,1192094463611175315614417776173362851,[1,0,7,2,4,6,5,3,9,8]⟩ := by
  have hp : [1,0,7,2,4,6,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 48833817430 1192094463611175315614417776173362851 [1,0,7,2,4,6,5,3,9,8]
  decide +kernel

theorem row4 : RegisteredMap (stage .c11) ⟨48839912278,1192094463611175315614417776173362851,[1,0,2,7,4,6,5,3,9,8]⟩ := by
  have hp : [1,0,2,7,4,6,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 48839912278 1192094463611175315614417776173362851 [1,0,2,7,4,6,5,3,9,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c11) ⟨52873098086,1192094463611175315614417776173362851,[1,0,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [1,0,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 52873098086 1192094463611175315614417776173362851 [1,0,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row6 : RegisteredMap (stage .c11) ⟨55271715686,1228997713662599815307684696289963683,[3,2,4,5,0,1,8,6,9,7]⟩ := by
  have hp : [3,2,4,5,0,1,8,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 55271715686 1228997713662599815307684696289963683 [3,2,4,5,0,1,8,6,9,7]
  decide +kernel

theorem row7 : RegisteredMap (stage .c11) ⟨55272076134,1192094463611175315614417776173362851,[1,0,7,2,4,5,6,3,9,8]⟩ := by
  have hp : [1,0,7,2,4,5,6,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 17916298368255803648833379 55272076134 1192094463611175315614417776173362851 [1,0,7,2,4,5,6,3,9,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check11
