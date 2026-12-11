import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23557
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[790]? = some 23557 ∧
    ordinaryCells[790]? = some 0x6e00003eaf5bfeafd001f6bd75ddb5d6c1c6db5d5bb5baffff576d0001d5daeb8d76edf7fa803bd7476beaebb4fd5debaeed7d5d775ebfffeffffab41d75a0dd5ddbdebbbddef7d5a37db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23557 0x6e00003eaf5bfeafd001f6bd75ddb5d6c1c6db5d5bb5baffff576d0001d5daeb8d76edf7fa803bd7476beaebb4fd5debaeed7d5d775ebfffeffffab41d75a0dd5ddbdebbbddef7d5a37db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 23557 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23557
