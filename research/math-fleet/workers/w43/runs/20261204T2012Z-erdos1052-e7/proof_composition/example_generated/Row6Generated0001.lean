import Row6Generated0000

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Row6.Generated
open Row6.ProofComposition

def node_000004 : Cert := .A 19 [3] node_000003

theorem node_000004_ok : check parameters node_000004 [] 2 2912 2275 14 = true := by
  rw [node_000004]
  apply advance_of_child
  · decide +kernel
  · change check parameters node_000003 [] 2 2912 2275 19 = true
    exact node_000003_ok

def node_000005 : Cert := .O 13

theorem node_000005_ok : check parameters node_000005 [7] 2 208 175 16 = true := by
  decide +kernel

def node_000006 : Cert := .A 16 [3] node_000005

theorem node_000006_ok : check parameters node_000006 [7] 2 208 175 14 = true := by
  rw [node_000006]
  apply advance_of_child
  · decide +kernel
  · change check parameters node_000005 [7] 2 208 175 16 = true
    exact node_000005_ok

def node_000007 : Cert := .K [7] 0 1 node_000004 node_000006

theorem node_000007_ok : check parameters node_000007 [7] 2 208 175 13 = true := by
  rw [node_000007]
  apply branch_of_children
  · decide +kernel
  · change check parameters node_000004 [] 2 2912 2275 14 = true
    exact node_000004_ok
  · change check parameters node_000006 [7] 2 208 175 14 = true
    exact node_000006_ok

end Row6.Generated

#print axioms Row6.Generated.node_000004_ok
#print axioms Row6.Generated.node_000005_ok
#print axioms Row6.Generated.node_000006_ok
#print axioms Row6.Generated.node_000007_ok
