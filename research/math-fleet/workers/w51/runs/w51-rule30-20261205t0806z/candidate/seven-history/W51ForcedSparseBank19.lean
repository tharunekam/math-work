import W51ForcedSparseLedger

namespace W51.ForcedSparseBank19
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨9,128,1,188⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank19
