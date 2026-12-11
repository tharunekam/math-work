import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23753
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[799]? = some 23753 ∧
    ordinaryCells[799]? = some 0x204eba275d13d1d1f5b775fabdffdffdffdadfff7ffdfdadbd7b47bd600fb5d6dfaeadd63b401f75efa8eed1d75b7bdea3affb756d1b4eed1d77ab6eea75dadbf7bd077fd5b5d6d6b75d6dd75d7af7aeeb6f5eddfdffbdefbfd83f5bef7fdeffb7fdead07b404feb6ed6fbedbab5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23753 0x204eba275d13d1d1f5b775fabdffdffdffdadfff7ffdfdadbd7b47bd600fb5d6dfaeadd63b401f75efa8eed1d75b7bdea3affb756d1b4eed1d77ab6eea75dadbf7bd077fd5b5d6d6b75d6dd75d7af7aeeb6f5eddfdffbdefbfd83f5bef7fdeffb7fdead07b404feb6ed6fbedbab5b28 = true := by decide +kernel

theorem closed : (searchMode 23753 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23753
