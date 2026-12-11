import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary22349
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[746]? = some 22349 ∧
    ordinaryCells[746]? = some 0xffedb7ffdb6ebd7aef5803ed75b7ebab603af580d7fd5ddafadb476d001f5dda3e8fa0e8dd7af5a3ada376ae0c1c6ebd7ad7bbde83eb5ffabefabdf5776bdbd77b5efef7bfec76b77efbfedff7ab41dd1ff7abdf56d0075bd75b75daebaffadeb7ddbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 22349 0xffedb7ffdb6ebd7aef5803ed75b7ebab603af580d7fd5ddafadb476d001f5dda3e8fa0e8dd7af5a3ada376ae0c1c6ebd7ad7bbde83eb5ffabefabdf5776bdbd77b5efef7bfec76b77efbfedff7ab41dd1ff7abdf56d0075bd75b75daebaffadeb7ddbab5b30 = true := by decide +kernel

theorem closed : (searchMode 22349 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary22349
