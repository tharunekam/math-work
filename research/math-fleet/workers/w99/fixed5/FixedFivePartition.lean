import SevenFixedData

/- Initial fixed-5 partition. The verified W43 base checker handles both cutoffs
and completeness of the retained child list. Each hole is an explicit state. -/
namespace ExponentSeven.FixedFive
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def remaining : List (List Nat × Nat) := [([13, 11, 7, 5, 23, 137, 547],14), ([17, 11, 7, 5, 23, 137, 547],18), ([31, 11, 7, 5, 23, 137, 547],32), ([17, 13, 7, 5, 23, 137, 547],18), ([31, 13, 7, 5, 23, 137, 547],32)]
def certificate : SevenFixed.SharpCert := .node 18 72 [(7, .node 32 128 [(11, .node 42 168 [(13, .cut), (17, .cut), (31, .cut), (41, .node 42 168 [])]), (13, .node 32 128 [(17, .cut), (31, .cut)]), (17, .node 32 128 [(31, .node 32 128 [])]), (31, .node 32 128 [])]), (11, .node 18 72 [(17, .node 18 72 [])]), (17, .node 18 72 [])]
theorem initial_partition : SevenFixed.sharpCheck (anchor := 5) remaining 8
    [5,23,137,547] 3 certificate = true := by decide +kernel
end ExponentSeven.FixedFive
#print axioms ExponentSeven.FixedFive.initial_partition
