import W51ForcedSparseLedger

namespace W51.ForcedSparseBank08
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨8,64,24,151⟩,
  ⟨8,88,40,62⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank08
