import RowSearch23

namespace FourTermInterval.MaskCapacity.Width23.RowSearch
set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem ground : geometric 0 = 0 ∧
    geometric 1 = 1 ∧
    geometric 211827 = 9 ∧
    geometric 1065805 = 6 ∧
    geometric 1051647 = 9 ∧
    geometric 2031615 = 12 ∧
    geometric 4194303 = 13 ∧
    geometric 6256637 = 12 ∧
    geometric 8386559 = 14 ∧
    geometric 8388607 = 14 := by decide +kernel

#print axioms ground
end FourTermInterval.MaskCapacity.Width23.RowSearch
