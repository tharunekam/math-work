import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20177
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[657]? = some 20177 ∧
    ordinaryCells[657]? = some 0x1fdb5c07df576b631baeb5d5b6ed7768eb68c00075b460edb76eef57d7fd5d60dfd58ebdbded5aedd8ebac758fa3d6dbbdfd7f6ef76f7bead1db5dedbab5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20177 0x1fdb5c07df576b631baeb5d5b6ed7768eb68c00075b460edb76eef57d7fd5d60dfd58ebdbded5aedd8ebac758fa3d6dbbdfd7f6ef76f7bead1db5dedbab5b31 = true := by decide +kernel

theorem closed : (searchMode 20177 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20177
