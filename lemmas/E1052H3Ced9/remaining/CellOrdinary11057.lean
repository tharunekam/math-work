import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11057
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[290]? = some 11057 ∧
    ordinaryCells[290]? = some 0xf7b5f6b001f7d5dadbebad756d8fadefad01d6d1bfebd401f51deafab6f6bef5afaefadbfed18fae3bbafaddebefb7af7bbdb7fdbec75df77bead1daddaef5fedbab5b2a := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11057 0xf7b5f6b001f7d5dadbebad756d8fadefad01d6d1bfebd401f51deafab6f6bef5afaefadbfed18fae3bbafaddebefb7af7bbdb7fdbec75df77bead1daddaef5fedbab5b2a = true := by decide +kernel

theorem closed : (searchMode 11057 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11057
