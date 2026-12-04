import SevenHighStrongData

/-! Kernel checks for complete sibling branches of the initial High state. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.RealSiblings.P19C0
open SevenHigh

def tree0 : SharpCert := .node 42 672 []
def tree1 : SharpCert := .node 42 672 [(41, tree0)]
def tree2 : SharpCert := .node 38 608 [(37, tree1)]
def tree3 : SharpCert := .node 32 512 [(31, tree2)]

theorem checked : SevenHighStrong.sharpCheck [] 64 [19, 7, 5, 23, 137, 547] 20 tree3 = true := by decide +kernel

end SevenHigh.RealSiblings.P19C0
#print axioms SevenHigh.RealSiblings.P19C0.checked
