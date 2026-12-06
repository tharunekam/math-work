import W51ForcedSparseLedger

namespace W51.ForcedSparseBank18
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨9,65,32,78⟩,
  ⟨9,97,31,48⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank18
