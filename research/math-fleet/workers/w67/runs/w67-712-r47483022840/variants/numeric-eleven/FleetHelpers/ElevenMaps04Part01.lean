import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row8 : RegisteredMap (stage .c4) ⟨247384521,3602667064261727530972963,[2,4,7,0,6,8,1,5,3]⟩ := by
  have hp : [2,4,7,0,6,8,1,5,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 247384521 3602667064261727530972963 [2,4,7,0,6,8,1,5,3]
  decide +kernel

theorem row9 : RegisteredMap (stage .c4) ⟨249481673,7835821106825126873000787,[0,1,2,6,4,5,3,7,8]⟩ := by
  have hp : [0,1,2,6,4,5,3,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 249481673 7835821106825126873000787 [0,1,2,6,4,5,3,7,8]
  decide +kernel

theorem row10 : RegisteredMap (stage .c4) ⟨250530214,16518481213350292192294755,[4,5,1,0,8,3,7,2,6]⟩ := by
  have hp : [4,5,1,0,8,3,7,2,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 250530214 16518481213350292192294755 [4,5,1,0,8,3,7,2,6]
  decide +kernel

theorem row11 : RegisteredMap (stage .c4) ⟨250530249,17502505297259290625436499,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 250530249 17502505297259290625436499 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row12 : RegisteredMap (stage .c4) ⟨250532391,17502505297404142623390547,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 250532391 17502505297404142623390547 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row13 : RegisteredMap (stage .c4) ⟨251054537,3607389430744322298279715,[2,4,7,1,5,8,0,6,3]⟩ := by
  have hp : [2,4,7,1,5,8,0,6,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251054537 3607389430744322298279715 [2,4,7,1,5,8,0,6,3]
  decide +kernel

theorem row14 : RegisteredMap (stage .c4) ⟨251316681,7835821106825126873000787,[0,1,2,6,7,5,3,4,8]⟩ := by
  have hp : [0,1,2,6,7,5,3,4,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251316681 7835821106825126873000787 [0,1,2,6,7,5,3,4,8]
  decide +kernel

theorem row15 : RegisteredMap (stage .c4) ⟨251447753,3607389430744322298279715,[0,7,8,5,2,4,6,3,1]⟩ := by
  have hp : [0,7,8,5,2,4,6,3,1].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 251447753 3607389430744322298279715 [0,7,8,5,2,4,6,3,1]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
