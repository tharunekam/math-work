prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem layer_20 : verifiedLayer 20 = true := by decide +kernel
#print axioms layer_20

theorem layer_21 : verifiedLayer 21 = true := by decide +kernel
#print axioms layer_21

theorem layer_22 : verifiedLayer 22 = true := by decide +kernel
#print axioms layer_22

theorem layer_23 : verifiedLayer 23 = true := by decide +kernel
#print axioms layer_23

end W9061561.Packed
