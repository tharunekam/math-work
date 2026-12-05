import FleetHelpers.ElevenRegistrationSupport
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.ElevenBroadCases.Check5
open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem row0 : RegisteredMap (stage .c5) ⟨130865638,3299250415199271208810275,[2,7,6,5,0,1,8,4,3]⟩ := by
  have hp : [2,7,6,5,0,1,8,4,3].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 130865638 3299250415199271208810275 [2,7,6,5,0,1,8,4,3]
  decide +kernel

theorem row1 : RegisteredMap (stage .c5) ⟨130890214,9600207722707406534144819,[0,1,2,3,4,5,6,7,8]⟩ := by
  have hp : [0,1,2,3,4,5,6,7,8].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 130890214 9600207722707406534144819 [0,1,2,3,4,5,6,7,8]
  decide +kernel

theorem row2 : RegisteredMap (stage .c5) ⟨131017190,9600207722707406534144819,[0,7,1,4,3,6,5,8,2]⟩ := by
  have hp : [0,7,1,4,3,6,5,8,2].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 131017190 9600207722707406534144819 [0,7,1,4,3,6,5,8,2]
  decide +kernel

theorem row3 : RegisteredMap (stage .c5) ⟨131021158,9600207722707406534144819,[0,2,8,4,3,6,5,1,7]⟩ := by
  have hp : [0,2,8,4,3,6,5,1,7].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 131021158 9600207722707406534144819 [0,2,8,4,3,6,5,1,7]
  decide +kernel

theorem row4 : RegisteredMap (stage .c5) ⟨131914182,3607389430375303003174691,[5,4,1,0,2,3,7,8,6]⟩ := by
  have hp : [5,4,1,0,2,3,7,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 131914182 3607389430375303003174691 [5,4,1,0,2,3,7,8,6]
  decide +kernel

theorem row5 : RegisteredMap (stage .c5) ⟨131914210,3607389430375303003174691,[5,4,1,7,2,3,0,8,6]⟩ := by
  have hp : [5,4,1,7,2,3,0,8,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 131914210 3607389430375303003174691 [5,4,1,7,2,3,0,8,6]
  decide +kernel

theorem row6 : RegisteredMap (stage .c5) ⟨149368310,3601486481648209374410531,[2,4,7,0,5,8,1,3,6]⟩ := by
  have hp : [2,4,7,0,5,8,1,3,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 149368310 3601486481648209374410531 [2,4,7,0,5,8,1,3,6]
  decide +kernel

theorem row7 : RegisteredMap (stage .c5) ⟨174795758,3601486481648209374410531,[2,4,7,0,8,5,1,3,6]⟩ := by
  have hp : [2,4,7,0,8,5,1,3,6].Perm (List.range 9) := by decide +kernel
  apply reflect _ _ hp (permFn_bijective 8 _ hp)
  change Coherent 8 57735883567118771 174795758 3601486481648209374410531 [2,4,7,0,8,5,1,3,6]
  decide +kernel

end FleetHelpers.ElevenBroadCases.Check5
