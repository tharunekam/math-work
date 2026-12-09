import E107FixedLeaves

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem first_leaf : OMA.E107CompactProof.replayLeaf ⟨0, by decide⟩ = true := by decide +kernel

#print axioms first_leaf
