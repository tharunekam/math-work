import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles15329
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[46]? = some 15329 ∧
    sixHolesCells[46]? = some 0x1e000dd768f5defbefa8dbb5daedd75ddafbdf5740747bd6baeb4744f7fdff7fd7fdff7575ebfeaed01ff7befb5f574600eae8eaebaefabaebbbfd5bac7c7b46b6f1f5f5defdbef7d58dbdbdebbbddef7d5a37db6b5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 15329 0x1e000dd768f5defbefa8dbb5daedd75ddafbdf5740747bd6baeb4744f7fdff7fd7fdff7575ebfeaed01ff7befb5f574600eae8eaebaefabaebbbfd5bac7c7b46b6f1f5f5defdbef7d58dbdbdebbbddef7d5a37db6b5b37 = true := by decide +kernel

theorem closed : (searchMode 15329 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles15329
