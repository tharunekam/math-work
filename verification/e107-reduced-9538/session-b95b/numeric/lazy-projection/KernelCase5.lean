import TrieNumeric
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem case5 : ExactTrieNumeric.success ⟨5, by decide⟩ = true := by decide +kernel
#print axioms case5
