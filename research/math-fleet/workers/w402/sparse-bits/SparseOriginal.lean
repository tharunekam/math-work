import SparseSample

namespace W402.SparseBits.Sample

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem originalChecks : masks.all (fun m => original (fun i => decide (i < 210)) 210 m) = true := by
  decide +kernel

#print axioms originalChecks

end W402.SparseBits.Sample
