import SparseBits
import SparseSample

namespace W402.SparseBits.Sample

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allBitsChecks : masks.all (fun m => allBits (fun i => decide (i < 210)) 210 m) = true := by
  decide +kernel

#print axioms allBitsChecks

end W402.SparseBits.Sample
