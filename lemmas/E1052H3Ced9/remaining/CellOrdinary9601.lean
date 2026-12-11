import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary9601
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[238]? = some 9601 ∧
    ordinaryCells[238]? = some 0xed700001bb475de8fb5d6ea00fd7563badd5b76bfd5eb7fa8ebadffff57401fab68e83ad7afa8eafa8dd5d7dff560fabfeb577d5bafabb6d07febfed75daea3efadaffb6aeedddb7aeef77bdf568ed7db6b5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 9601 0xed700001bb475de8fb5d6ea00fd7563badd5b76bfd5eb7fa8ebadffff57401fab68e83ad7afa8eafa8dd5d7dff560fabfeb577d5bafabb6d07febfed75daea3efadaffb6aeedddb7aeef77bdf568ed7db6b5b2d = true := by decide +kernel

theorem closed : (searchMode 9601 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary9601
