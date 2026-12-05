import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check9
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c9) ⟨33770922950,1192094463611175315614417758961004067,[6,4,0,1,7,2,3,9,8,5]⟩ := by
  have hp : [6,4,0,1,7,2,3,9,8,5].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 33770922950 1192094463611175315614417758961004067 [6,4,0,1,7,2,3,9,8,5]
  decide +kernel

theorem row1 : RegisteredMap (stage .c9) ⟨36236584782,1192084322406373489779205803084590755,[1,0,2,3,6,4,5,7,9,8]⟩ := by
  have hp : [1,0,2,3,6,4,5,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 36236584782 1192084322406373489779205803084590755 [1,0,2,3,6,4,5,7,9,8]
  decide +kernel

theorem row2 : RegisteredMap (stage .c9) ⟨46690427718,950814800120264502385234662842429027,[0,1,2,3,4,5,6,7,8,9]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8,9].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 46690427718 950814800120264502385234662842429027 [0,1,2,3,4,5,6,7,8,9]
  decide +kernel

theorem row3 : RegisteredMap (stage .c9) ⟨46956701518,1228997713662599815307689094336474659,[3,2,4,5,8,0,1,6,9,7]⟩ := by
  have hp : [3,2,4,5,8,0,1,6,9,7].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 46956701518 1228997713662599815307689094336474659 [3,2,4,5,8,0,1,6,9,7]
  decide +kernel

theorem row4 : RegisteredMap (stage .c9) ⟨46956865358,1192084322406373489779205803084590755,[1,0,7,2,6,4,5,3,9,8]⟩ := by
  have hp : [1,0,7,2,6,4,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 46956865358 1192084322406373489779205803084590755 [1,0,7,2,6,4,5,3,9,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c9) ⟨46960928590,1192084322406373489779205803084590755,[1,0,2,7,6,4,5,3,9,8]⟩ := by
  have hp : [1,0,2,7,6,4,5,3,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 15498446729198069113354083 46960928590 1192084322406373489779205803084590755 [1,0,2,7,6,4,5,3,9,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check9
