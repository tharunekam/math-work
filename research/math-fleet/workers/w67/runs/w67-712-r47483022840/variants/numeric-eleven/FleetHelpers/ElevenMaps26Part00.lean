import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check26
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c26) ⟨45886331894,947339015746503470837558567911550627,[0,1,2,3,4,5,6,7,9,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,9,8].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 45886331894 947339015746503470837558567911550627 [0,1,2,3,4,5,6,7,9,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c26) ⟨49080390630,1192563489072005443947296628425862819,[8,6,0,1,2,3,7,5,9,4]⟩ := by
  have hp : [8,6,0,1,2,3,7,5,9,4].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 49080390630 1192563489072005443947296628425862819 [8,6,0,1,2,3,7,5,9,4]
  decide +kernel

theorem row2 : RegisteredMap (stage .c26) ⟨49107686374,855104802653499003692692999949233827,[5,8,2,4,0,7,9,6,3,1]⟩ := by
  have hp : [5,8,2,4,0,7,9,6,3,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 49107686374 855104802653499003692692999949233827 [5,8,2,4,0,7,9,6,3,1]
  decide +kernel

theorem row3 : RegisteredMap (stage .c26) ⟨55527164886,1192563489072005443947296628425862819,[8,6,0,1,2,7,3,5,9,4]⟩ := by
  have hp : [8,6,0,1,2,7,3,5,9,4].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 55527164886 1192563489072005443947296628425862819 [8,6,0,1,2,7,3,5,9,4]
  decide +kernel

theorem row4 : RegisteredMap (stage .c26) ⟨55550266326,855104802653499003692692999949233827,[5,8,2,4,0,9,7,6,3,1]⟩ := by
  have hp : [5,8,2,4,0,9,7,6,3,1].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 55550266326 855104802653499003692692999949233827 [5,8,2,4,0,9,7,6,3,1]
  decide +kernel

theorem row5 : RegisteredMap (stage .c26) ⟨57678971846,1134817047213541579750180997759233635,[4,5,1,0,2,3,7,9,8,6]⟩ := by
  have hp : [4,5,1,0,2,3,7,9,8,6].Perm (List.range 10) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 9 _ hp)
  change Coherent 9 16518481213350292192294755 57678971846 1134817047213541579750180997759233635 [4,5,1,0,2,3,7,9,8,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check26
