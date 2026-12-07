prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem layer_8 : verifiedLayer 8 = true := by decide +kernel
#print axioms layer_8

theorem layer_9 : verifiedLayer 9 = true := by decide +kernel
#print axioms layer_9

theorem layer_10 : verifiedLayer 10 = true := by decide +kernel
#print axioms layer_10

theorem layer_11 : verifiedLayer 11 = true := by decide +kernel
#print axioms layer_11

end W9061561.Packed
