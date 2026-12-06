import W51ForcedSparseLedger

namespace W51.ForcedSparseBank01
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨6,1,31,80⟩,
  ⟨6,32,32,78⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank01
