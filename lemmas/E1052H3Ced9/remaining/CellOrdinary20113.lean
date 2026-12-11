import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20113
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[652]? = some 20113 ∧
    ordinaryCells[652]? = some 0x1e8000ed76b5f5d75dd1e837ff7ff55dffefeaed6ee80027daf7adfeebfdffb5ff55da03afb5d5f77d5dafab7d5dbd5d75afbfeeadb768eb68dbdbb6d76dadbfed6c71d5ddadd1b5b6daebedb7d63fdff7dadbd7f6bdebbbef5dde0fd5b6ef7ef77bfd5a031f6fb6fab5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20113 0x1e8000ed76b5f5d75dd1e837ff7ff55dffefeaed6ee80027daf7adfeebfdffb5ff55da03afb5d5f77d5dafab7d5dbd5d75afbfeeadb768eb68dbdbb6d76dadbfed6c71d5ddadd1b5b6daebedb7d63fdff7dadbd7f6bdebbbef5dde0fd5b6ef7ef77bfd5a031f6fb6fab5b2f = true := by decide +kernel

theorem closed : (searchMode 20113 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20113
