import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20981
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[687]? = some 20981 ∧
    ordinaryCells[687]? = some 0x780003efabb58f5001f6edd5ff6a31df6d6fa8f6bd7afbd5db401d1f7bb77fffaffbfffeab7a83dbeb6babdbdebbbddef7d5a37db6b5b29 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20981 0x780003efabb58f5001f6edd5ff6a31df6d6fa8f6bd7afbd5db401d1f7bb77fffaffbfffeab7a83dbeb6babdbdebbbddef7d5a37db6b5b29 = true := by decide +kernel

theorem closed : (searchMode 20981 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20981
