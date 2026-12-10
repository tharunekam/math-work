import TrieNumeric
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem case6 : ExactTrieNumeric.success ⟨6, by decide⟩ = true := by decide +kernel
#print axioms case6
