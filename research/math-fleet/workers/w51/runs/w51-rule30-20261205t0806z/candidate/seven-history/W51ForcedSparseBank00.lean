import W51ForcedSparseLedger

namespace W51.ForcedSparseBank00
open W51.ForcedSparseLedger

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def entries : List Batch := [
  ⟨1,1,1,8⟩,
  ⟨2,1,3,24⟩,
  ⟨3,1,7,29⟩,
  ⟨4,1,15,61⟩,
  ⟨5,1,31,98⟩]

theorem tested_entries : allTested entries=true := by decide +kernel

#print axioms tested_entries
end W51.ForcedSparseBank00
