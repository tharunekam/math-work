import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary10301
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[262]? = some 10301 ∧
    ordinaryCells[262]? = some 0xf00004f47df46eba83efa80df5d6ea00ef5ff6add6ed07fd7fdaebfedd775d46dedef5ddefbdf57501bedb5f56ed2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 10301 0xf00004f47df46eba83efa80df5d6ea00ef5ff6add6ed07fd7fdaebfedd775d46dedef5ddefbdf57501bedb5f56ed2a = true := by decide +kernel

theorem closed : (searchMode 10301 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary10301
