module
public import MathFleet.W406.LucasArithmetic.Core
@[expose] public section

namespace MathFleet.W406.LucasScalars

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

def rows44 : List Entry := [
  ⟨20340911,13,[2,5,863,2357]⟩,
  ⟨21111169,23,[2,2,2,2,2,2,2,3,13,4229]⟩,
  ⟨21486463,6,[2,3,23,155699]⟩,
  ⟨21918671,11,[2,5,223,9829]⟩,
  ⟨22368223,3,[2,3,3,29,73,587]⟩,
  ⟨22368253,2,[2,2,3,257,7253]⟩,
  ⟨22721899,2,[2,3,397,9539]⟩,
  ⟨23267863,3,[2,3,3,1292659]⟩,
  ⟨23752423,3,[2,3,3,23,57373]⟩,
  ⟨24412447,3,[2,3,3,1356247]⟩,
  ⟨24948607,3,[2,3,23,347,521]⟩,
  ⟨25010143,3,[2,3,251,16607]⟩,
  ⟨25083391,3,[2,3,5,41,20393]⟩,
  ⟨25152161,3,[2,2,2,2,2,5,11,31,461]⟩,
  ⟨25161727,3,[2,3,101,41521]⟩,
  ⟨26505709,2,[2,2,3,2208809]⟩]

theorem good44 : rows44.all checks = true := by decide +kernel

#print axioms good44
end MathFleet.W406.LucasScalars
