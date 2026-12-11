import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11117
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[293]? = some 11117 ∧
    ordinaryCells[293]? = some 0xdc0001c1d18dd4dbd0007df51f6bada0fead1dfab44f5da36bd7563a3b5d7fffabfeb6d0001dfffeaebfeadd1ff57afa8d6fb5f6aedeedefd5e3daf507fdbaebad06eaeedef5ddeef7bead1d7db6b5b34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11117 0xdc0001c1d18dd4dbd0007df51f6bada0fead1dfab44f5da36bd7563a3b5d7fffabfeb6d0001dfffeaebfeadd1ff57afa8d6fb5f6aedeedefd5e3daf507fdbaebad06eaeedef5ddeef7bead1d7db6b5b34 = true := by decide +kernel

theorem closed : (searchMode 11117 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11117
