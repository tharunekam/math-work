prelude
import PackedData

namespace W9061561.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000

theorem layer_4 : verifiedLayer 4 = true := by decide +kernel
#print axioms layer_4

theorem layer_5 : verifiedLayer 5 = true := by decide +kernel
#print axioms layer_5

theorem layer_6 : verifiedLayer 6 = true := by decide +kernel
#print axioms layer_6

theorem layer_7 : verifiedLayer 7 = true := by decide +kernel
#print axioms layer_7

end W9061561.Packed
