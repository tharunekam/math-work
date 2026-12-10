import TrieNumeric
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem case0 : ExactTrieNumeric.success ⟨0, by decide⟩ = true := by decide +kernel
#print axioms case0
