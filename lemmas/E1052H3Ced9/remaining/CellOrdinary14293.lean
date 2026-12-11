import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary14293
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[425]? = some 14293 ∧
    ordinaryCells[425]? = some 0x13b5c07bed75ed7560000e80ed75dded6d7476ddaeb8e3feaddaffbff7fef5bfef5b7af5bed007575f51d6fbeaed75803a3a307dd3deac7575d6bedd5bebeaed075b476babdbdebbbc1b7ac776ebd7b77bbdefab460dff6d6d7db7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 14293 0x13b5c07bed75ed7560000e80ed75dded6d7476ddaeb8e3feaddaffbff7fef5bfef5b7af5bed007575f51d6fbeaed75803a3a307dd3deac7575d6bedd5bebeaed075b476babdbdebbbc1b7ac776ebd7b77bbdefab460dff6d6d7db7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 14293 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary14293
