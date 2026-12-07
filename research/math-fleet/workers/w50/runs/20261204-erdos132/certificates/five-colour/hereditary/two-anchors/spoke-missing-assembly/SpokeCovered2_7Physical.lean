import SpokeCovered2_7
import AllExactPolygonObservers

namespace Erdos132.SpokeCovered2_7Physical
open ObserverHoleNormalization
set_option maxHeartbeats 0

theorem lower {z w p : ℂ} (prim : IsPrimitiveRoot z 7) (wu : ‖w‖=1) (away : w^(2*7)≠1)
    (nc : p≠0) (oc : ‖p‖≠1) : 2≤(newLengths 7 z w p).card := by
  apply SpokeHoleCounting.two_order (by decide) (by decide) prim wu away nc oc [1,1,1,1,1,1,1] (fun _ h=>CompactSpokeFields.modulus7 h)
  · intro j hj k hk
    exact SpokeCovered2_7.all ⟨j,hj⟩ ⟨k,hk⟩
  · intro q qn qo
    exact ((ExactInternalIntegration.exact7 prim).2.2.2 q qn qo).trans (by decide)

end Erdos132.SpokeCovered2_7Physical
#print axioms Erdos132.SpokeCovered2_7Physical.lower
