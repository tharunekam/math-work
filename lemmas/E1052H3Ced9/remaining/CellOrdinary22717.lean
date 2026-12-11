import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22717
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[759]? = some 22717 ∧
    ordinaryCells[759]? = some 0x3c07dfff546eef5075bea377abbadbbbd400006e8ebbd00637daebb6bafb6bfff5401fa3fdff5d5d5d6ed0075a0eb77faffb5d7fdb775d46dedef5ddefbdf57501bedb5f56ed2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22717 0x3c07dfff546eef5075bea377abbadbbbd400006e8ebbd00637daebb6bafb6bfff5401fa3fdff5d5d5d6ed0075a0eb77faffb5d7fdb775d46dedef5ddefbdf57501bedb5f56ed2e = true := by decide +kernel

theorem closed : (searchMode 22717 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22717
