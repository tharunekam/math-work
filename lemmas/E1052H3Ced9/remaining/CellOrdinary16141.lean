import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16141
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[495]? = some 16141 ∧
    ordinaryCells[495]? = some 0x4fad7ff57adba1ff7adda383abad7ed76ffbd6edefed8edbadf6b7deaf6bfeb76bdbb007fbeffb5d7d5bf5ffff7fffed5b6ed1d6d1b7b7bd77783f56f63ebafb1d77f7fb6fbedef7defab460c75ed7db77b6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16141 0x4fad7ff57adba1ff7adda383abad7ed76ffbd6edefed8edbadf6b7deaf6bfeb76bdbb007fbeffb5d7d5bf5ffff7fffed5b6ed1d6d1b7b7bd77783f56f63ebafb1d77f7fb6fbedef7defab460c75ed7db77b6b5b2a = true := by decide +kernel

theorem closed : (searchMode 16141 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16141
