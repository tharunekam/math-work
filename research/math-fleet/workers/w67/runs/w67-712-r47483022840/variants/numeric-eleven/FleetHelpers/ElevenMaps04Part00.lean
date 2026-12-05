import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check4
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c4) ⟨117361097,7835821106825126873000787,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 117361097 7835821106825126873000787 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row1 : RegisteredMap (stage .c4) ⟨180275673,3601486481648209374410531,[2,4,7,0,5,8,1,6,3]⟩ := by
  have hp : [2,4,7,0,5,8,1,6,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 180275673 3601486481648209374410531 [2,4,7,0,5,8,1,6,3]
  decide +kernel

theorem row2 : RegisteredMap (stage .c4) ⟨180278873,16295201966911710432261923,[2,3,5,4,0,1,8,7,6]⟩ := by
  have hp : [2,3,5,4,0,1,8,7,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 180278873 16295201966911710432261923 [2,3,5,4,0,1,8,7,6]
  decide +kernel

theorem row3 : RegisteredMap (stage .c4) ⟨184469961,3602667064261727530972963,[2,4,7,0,5,8,1,6,3]⟩ := by
  have hp : [2,4,7,0,5,8,1,6,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 184469961 3602667064261727530972963 [2,4,7,0,5,8,1,6,3]
  decide +kernel

theorem row4 : RegisteredMap (stage .c4) ⟨184469969,12671524385283643586505555,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 184469969 12671524385283643586505555 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row5 : RegisteredMap (stage .c4) ⟨218024393,3607389430744322298279715,[2,4,7,0,5,8,1,6,3]⟩ := by
  have hp : [2,4,7,0,5,8,1,6,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 218024393 3607389430744322298279715 [2,4,7,0,5,8,1,6,3]
  decide +kernel

theorem row6 : RegisteredMap (stage .c4) ⟨243190217,7835821106825126873000787,[0,1,2,3,7,5,6,4,8]⟩ := by
  have hp : [0,1,2,3,7,5,6,4,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 243190217 7835821106825126873000787 [0,1,2,3,7,5,6,4,8]
  decide +kernel

theorem row7 : RegisteredMap (stage .c4) ⟨247384473,12671524385283643586505555,[0,1,2,3,7,5,6,4,8]⟩ := by
  have hp : [0,1,2,3,7,5,6,4,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 27350347158519187 247384473 12671524385283643586505555 [0,1,2,3,7,5,6,4,8]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check4
