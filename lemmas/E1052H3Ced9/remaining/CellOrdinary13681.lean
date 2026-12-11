import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary13681
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[401]? = some 13681 ∧
    ordinaryCells[401]? = some 0x1e0ff5dd5febbabfadb63f6df51bb7bfa8eebbbebd76ffadff5b7afed5ef6beddb776d7ebbb5ddf56badb5deddf401f7d5dac63fafad7fda8df5f57683ada3adedef5ddefbdf568fafaf76c6fb6d6beaed2c := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 13681 0x1e0ff5dd5febbabfadb63f6df51bb7bfa8eebbbebd76ffadff5b7afed5ef6beddb776d7ebbb5ddf56badb5deddf401f7d5dac63fafad7fda8df5f57683ada3adedef5ddefbdf568fafaf76c6fb6d6beaed2c = true := by decide +kernel

theorem closed : (searchMode 13681 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary13681
