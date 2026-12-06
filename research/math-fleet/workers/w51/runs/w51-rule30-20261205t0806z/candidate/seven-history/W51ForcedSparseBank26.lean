import W51ForcedSparseLedger

namespace W51.ForcedSparseBank26
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨9,361,56,71⟩,
  ⟨9,417,95,44⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank26
