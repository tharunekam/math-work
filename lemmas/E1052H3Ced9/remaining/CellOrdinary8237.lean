import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary8237
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[188]? = some 8237 ∧
    ordinaryCells[188]? = some 0x3c01defabedafbdf5adeaed6ea00c1836836f7bb5ff6add6ed1d6d1b7b7bd777bef7d5a37db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 8237 0x3c01defabedafbdf5adeaed6ea00c1836836f7bb5ff6add6ed1d6d1b7b7bd777bef7d5a37db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 8237 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary8237
