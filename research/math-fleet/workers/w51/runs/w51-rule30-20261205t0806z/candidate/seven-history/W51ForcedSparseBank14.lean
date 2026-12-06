import W51ForcedSparseLedger

namespace W51.ForcedSparseBank14
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨9,16,11,95⟩,
  ⟨9,27,5,29⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank14
