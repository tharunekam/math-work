import BlockCoverage

namespace W402.BlockNumbers
open W402.BlockData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit0 : test current 0 = true := by decide +kernel
#print axioms unit0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unit1 : test current 1 = true := by decide +kernel
#print axioms unit1

end W402.BlockNumbers
