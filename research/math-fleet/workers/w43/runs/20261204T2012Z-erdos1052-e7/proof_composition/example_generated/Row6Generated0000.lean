import Row6ProofComposition

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Row6.Generated
open Row6.ProofComposition

def parameters : Params := ⟨5, 2, 8796093022208⟩

def node_000000 : Cert := .T

theorem node_000000_ok : check parameters node_000000 [19] 1 58240 43225 20 = true := by
  decide +kernel

def node_000001 : Cert := .T

theorem node_000001_ok : check parameters node_000001 [] 2 2912 2275 28 = true := by
  decide +kernel

def node_000002 : Cert := .A 28 [2] node_000001

theorem node_000002_ok : check parameters node_000002 [] 2 2912 2275 20 = true := by
  rw [node_000002]
  apply advance_of_child
  · decide +kernel
  · change check parameters node_000001 [] 2 2912 2275 28 = true
    exact node_000001_ok

def node_000003 : Cert := .K [] 1 2 node_000000 node_000002

theorem node_000003_ok : check parameters node_000003 [] 2 2912 2275 19 = true := by
  rw [node_000003]
  apply branch_of_children
  · decide +kernel
  · change check parameters node_000000 [19] 1 58240 43225 20 = true
    exact node_000000_ok
  · change check parameters node_000002 [] 2 2912 2275 20 = true
    exact node_000002_ok

end Row6.Generated

#print axioms Row6.Generated.node_000000_ok
#print axioms Row6.Generated.node_000001_ok
#print axioms Row6.Generated.node_000002_ok
#print axioms Row6.Generated.node_000003_ok
