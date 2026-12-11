import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary12073
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[330]? = some 12073 ∧
    ordinaryCells[330]? = some 0x3b5c01f5dad7475d5dd7df576bb5b7fdb57d6b7dd7d6fbafaa35ac6fbaef7d77bebaef5ff6adbbda3aeddba8eb68c1d7dd7b5d5890eadafbfeaeaedd8ebaf5bbdfd7f6ef76f7bead1db5dedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 12073 0x3b5c01f5dad7475d5dd7df576bb5b7fdb57d6b7dd7d6fbafaa35ac6fbaef7d77bebaef5ff6adbbda3aeddba8eb68c1d7dd7b5d5890eadafbfeaeaedd8ebaf5bbdfd7f6ef76f7bead1db5dedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 12073 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary12073
