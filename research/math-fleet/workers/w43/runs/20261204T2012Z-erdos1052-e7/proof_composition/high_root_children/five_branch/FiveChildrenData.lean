import HighChildrenData

/-! The complete two-node sibling in the initial five-prime branch. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.InitialChildren
open SevenHigh

theorem five_children : exactCandidates [5, 23, 137, 547] 6 12 [7, 11] = true := by decide +kernel

def elevenAfterFiveCert : SharpCert := .node 18 288 [(17, .node 18 288 [])]
def fiveCert : SharpCert := .node 12 192 [(7, .cut), (11, elevenAfterFiveCert)]

theorem eleven_after_five_checked : SevenHighStrong.sharpCheck [] 16 [11, 5, 23, 137, 547] 12 elevenAfterFiveCert = true := by decide +kernel

theorem five_checked : SevenHighStrong.sharpCheck [([7, 5, 23, 137, 547], 8)] 16 [5, 23, 137, 547] 6 fiveCert = true := by decide +kernel

end SevenHigh.InitialChildren

#print axioms SevenHigh.InitialChildren.five_children
#print axioms SevenHigh.InitialChildren.eleven_after_five_checked
#print axioms SevenHigh.InitialChildren.five_checked
