prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem layer_0 : verifiedLayer 0 = true := by decide +kernel
#print axioms layer_0

theorem layer_1 : verifiedLayer 1 = true := by decide +kernel
#print axioms layer_1

theorem layer_2 : verifiedLayer 2 = true := by decide +kernel
#print axioms layer_2

theorem layer_3 : verifiedLayer 3 = true := by decide +kernel
#print axioms layer_3

end W9061561.Packed
