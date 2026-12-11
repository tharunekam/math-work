import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11161
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[295]? = some 11161 ∧
    ordinaryCells[295]? = some 0x780003efabac6003aeb5ebfed463aeafd5ebef576d0075b4001f577abbeb6babdbdebbbddef7d5a37db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11161 0x780003efabac6003aeb5ebfed463aeafd5ebef576d0075b4001f577abbeb6babdbdebbbddef7d5a37db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 11161 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11161
