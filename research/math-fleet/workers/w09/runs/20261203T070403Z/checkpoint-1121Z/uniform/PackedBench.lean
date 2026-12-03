import PackedNum

namespace MO121687.FiniteGrid.Packed

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem all_381 : packedCheck r381 = true := by decide +kernel

end MO121687.FiniteGrid.Packed
