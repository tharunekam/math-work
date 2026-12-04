import Row6Generated0001

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Row6.Generated
open Row6.ProofComposition

def node_000008 : Cert := .A 13 [3] node_000007

theorem node_000008_ok : check parameters node_000008 [7] 2 208 175 8 = true := by
  rw [node_000008]
  apply advance_of_child
  · decide +kernel
  · change check parameters node_000007 [7] 2 208 175 13 = true
    exact node_000007_ok

def node_000009 : Cert := .T

theorem node_000009_ok : check parameters node_000009 [] 2 26 25 12 = true := by
  decide +kernel

def node_000010 : Cert := .A 12 [3] node_000009

theorem node_000010_ok : check parameters node_000010 [] 2 26 25 8 = true := by
  rw [node_000010]
  apply advance_of_child
  · decide +kernel
  · change check parameters node_000009 [] 2 26 25 12 = true
    exact node_000009_ok

def node_000011 : Cert := .K [] 0 3 node_000008 node_000010

theorem node_000011_ok : check parameters node_000011 [] 2 26 25 7 = true := by
  rw [node_000011]
  apply branch_of_children
  · decide +kernel
  · change check parameters node_000008 [7] 2 208 175 8 = true
    exact node_000008_ok
  · change check parameters node_000010 [] 2 26 25 8 = true
    exact node_000010_ok

end Row6.Generated

#print axioms Row6.Generated.node_000008_ok
#print axioms Row6.Generated.node_000009_ok
#print axioms Row6.Generated.node_000010_ok
#print axioms Row6.Generated.node_000011_ok
