import W51ForcedSparseLedger

namespace W51.ForcedSparseBank10
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨8,132,60,62⟩,
  ⟨8,192,64,56⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank10
