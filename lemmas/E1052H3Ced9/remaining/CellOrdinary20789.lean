import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20789
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[680]? = some 20789 ∧
    ordinaryCells[680]? = some 0x7ff7ff5ffdae83d7a38fbfafffb5d7daf5ebbd600fb5d6dd6b5ebab60c6daeb7b476da03ada376ae3ddef406f56db5f5075d6fadeaedf5dbb6bdbd7776d7bfbdeffb01ba3ec776b6efdf7fdbfef5683ba3db5baf6836ed6fbbebab5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20789 0x7ff7ff5ffdae83d7a38fbfafffb5d7daf5ebbd600fb5d6dd6b5ebab60c6daeb7b476da03ada376ae3ddef406f56db5f5075d6fadeaedf5dbb6bdbd7776d7bfbdeffb01ba3ec776b6efdf7fdbfef5683ba3db5baf6836ed6fbbebab5b2e = true := by decide +kernel

theorem closed : (searchMode 20789 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20789
