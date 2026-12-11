import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7417
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[161]? = some 7417 ∧
    ordinaryCells[161]? = some 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7417 0x3d007a3d1df5baeeba89e827c01e8f5dea27aeb744f8fffff57ff7ff7ff6a0000000000fb475df5bb7a8000e803aedbbd47d46ffafaffba83d076da7af6a1d53a7776bffefffbfb576bd5bb741ff7ad1c06ddefab6d7fdeb5ed80efbf576b6faeb5ffbab6dda3ada36f63bb5dbd5fdfedbefbd777bf6fef7dfead1f6a375b75fb6fab5b36 = true := by decide +kernel

theorem closed : (searchMode 7417 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7417
