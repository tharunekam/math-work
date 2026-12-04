import SevenHighStrongData

/-! Complete seven-node search certificate from the exact initial High state. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.InitialChildren
open SevenHigh

/-- List exactly the primes retained after the existing computational filters,
checking equality by two-sided membership to allow harmless duplicate candidates. -/
def exactCandidates (X : List Nat) (N U : Nat) (expected : List Nat) : Bool :=
  let S := succProd X
  let known := X.filter (fun q => decide (N ≤ q))
  let cs := (rangeCandidates (X.any seedResidues) (opens X) S N U).filter
    (fun p => !fastSkip known S X.prod p)
  cs.all (fun p => expected.contains p) && expected.all (fun p => cs.contains p)

theorem root_children : exactCandidates [23, 137, 547] 3 8 [5, 7] = true := by decide +kernel
theorem seven_children : exactCandidates [7, 23, 137, 547] 8 14 [11, 13] = true := by decide +kernel

def node0 : SharpCert := .node 18 288 []
def node1 : SharpCert := .node 18 288 [(17, node0)]
def node2 : SharpCert := .node 18 288 [(13, node1), (17, node0)]
def node3 : SharpCert := .node 14 224 [(11, node2), (13, node1)]

def sevenCert : SharpCert := node3
def initialCert : SharpCert := .node 8 128 [(5, .cut), (7, sevenCert)]

theorem seven_checked : SevenHighStrong.sharpCheck [] 16 [7, 23, 137, 547] 8 sevenCert = true := by decide +kernel

theorem initial_checked : SevenHighStrong.sharpCheck [([5, 23, 137, 547], 6)] 16 [23, 137, 547] 3 initialCert = true := by decide +kernel

end SevenHigh.InitialChildren

#print axioms SevenHigh.InitialChildren.root_children
#print axioms SevenHigh.InitialChildren.seven_children
#print axioms SevenHigh.InitialChildren.seven_checked
#print axioms SevenHigh.InitialChildren.initial_checked
