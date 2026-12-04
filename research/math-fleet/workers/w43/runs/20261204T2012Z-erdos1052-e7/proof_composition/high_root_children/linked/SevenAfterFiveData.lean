import SevenHighStrongData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace SevenHigh.RealSiblings
open SevenHigh

def root : SharpCert := .node 20 320 [(11,.cut),(13,.cut),(17,.cut),(19,.cut)]
theorem root_checked : SevenHighStrong.sharpCheck [([11, 7, 5, 23, 137, 547], 12), ([13, 7, 5, 23, 137, 547], 14), ([17, 7, 5, 23, 137, 547], 18), ([19, 7, 5, 23, 137, 547], 20)] 3 [7, 5, 23, 137, 547] 8 root = true := by decide +kernel

end SevenHigh.RealSiblings
#print axioms SevenHigh.RealSiblings.root_checked
