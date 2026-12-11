import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21433
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[706]? = some 21433 ∧
    ordinaryCells[706]? = some 0xed70007df507b6bb77bd5dadd6feb47d75affb57d6bb5f57df57beb401d75ebd75feffabd575d68fabfeffdffbd7abbb7df7d7af6ef77bdf568ed7db6b5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21433 0xed70007df507b6bb77bd5dadd6feb47d75affb57d6bb5f57df57beb401d75ebd75feffabd575d68fabfeffdffbd7abbb7df7d7af6ef77bdf568ed7db6b5b30 = true := by decide +kernel

theorem closed : (searchMode 21433 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21433
