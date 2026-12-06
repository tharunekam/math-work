import W51ForcedSparseLedger

namespace W51.ForcedSparseBank13
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨9,8,1,148⟩,
  ⟨9,9,7,85⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank13
