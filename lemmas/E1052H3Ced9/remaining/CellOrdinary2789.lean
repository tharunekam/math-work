import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary2789
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[5]? = some 2789 ∧
    ordinaryCells[5]? = some 0xdc07ea3bfd5f575e8000347b6d7df7d5d6d01defbed4dbd75edb6eebea3ad01faffbd46d747fd5debdf5a003dbefb5f7bea03dfa3aeb7df6fafeddefdbefb683feadb5b75dda3ed7afbd5d41f6bef68faad1f57fd7abbb7ddebbbddef7d5d4076bedb5f56ed32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 2789 0xdc07ea3bfd5f575e8000347b6d7df7d5d6d01defbed4dbd75edb6eebea3ad01faffbd46d747fd5debdf5a003dbefb5f7bea03dfa3aeb7df6fafeddefdbefb683feadb5b75dda3ed7afbd5d41f6bef68faad1f57fd7abbb7ddebbbddef7d5d4076bedb5f56ed32 = true := by decide +kernel

theorem closed : (searchMode 2789 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary2789
