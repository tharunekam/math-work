import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23917
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[809]? = some 23917 ∧
    ordinaryCells[809]? = some 0x37001f7d75775fea0037bebd75dbd47df576b75006efafad7fdab75ff576d0006fb57df6bd7ad0075a3ad75bbfd7fdaebb5d46eaeedef5ddeef7bead1d7db6b5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23917 0x37001f7d75775fea0037bebd75dbd47df576b75006efafad7fdab75ff576d0006fb57df6bd7ad0075a3ad75bbfd7fdaebb5d46eaeedef5ddeef7bead1d7db6b5b2a = true := by decide +kernel

theorem closed : (searchMode 23917 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23917
