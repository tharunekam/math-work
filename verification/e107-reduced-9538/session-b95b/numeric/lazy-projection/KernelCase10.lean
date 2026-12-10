import TrieNumeric
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem case10 : ExactTrieNumeric.success ⟨10, by decide⟩ = true := by decide +kernel
#print axioms case10
