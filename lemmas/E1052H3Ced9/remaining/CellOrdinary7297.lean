import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary7297
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[155]? = some 7297 ∧
    ordinaryCells[155]? = some 0x1d6befab775eb7f7b476b8000ffaba3ebd63beb6803efabed6c7df75df75affb56effabfef5efad075b401f5dbaef47add6ebd768fab07beba3b75d75ff5637ffd7abbb7df6f5ddeef7bead001dfeb4768fd5f51d76bfeffbfed6b5d776fab63b5f6dad76bed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 7297 0x1d6befab775eb7f7b476b8000ffaba3ebd63beb6803efabed6c7df75df75affb56effabfef5efad075b401f5dbaef47add6ebd768fab07beba3b75d75ff5637ffd7abbb7df6f5ddeef7bead001dfeb4768fd5f51d76bfeffbfed6b5d776fab63b5f6dad76bed30 = true := by decide +kernel

theorem closed : (searchMode 7297 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary7297
