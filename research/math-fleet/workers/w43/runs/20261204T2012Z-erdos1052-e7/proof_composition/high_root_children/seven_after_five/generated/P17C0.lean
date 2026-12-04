import SevenHighStrongData

/-! Kernel checks for complete sibling branches of the initial High state. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.RealSiblings.P17C0
open SevenHigh

def tree0 : SharpCert := .node 42 672 []
def tree1 : SharpCert := .node 48 768 []
def tree2 : SharpCert := .node 48 768 [(41, tree0), (47, tree1)]
def tree3 : SharpCert := .node 38 608 [(37, tree2)]
def tree4 : SharpCert := .node 32 512 [(31, tree3)]
def tree5 : SharpCert := .node 20 320 [(19, tree4)]

theorem checked : SevenHighStrong.sharpCheck [] 64 [17, 7, 5, 23, 137, 547] 18 tree5 = true := by decide +kernel

end SevenHigh.RealSiblings.P17C0
#print axioms SevenHigh.RealSiblings.P17C0.checked
