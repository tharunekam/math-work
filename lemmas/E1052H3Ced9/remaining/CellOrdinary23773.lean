import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23773
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[800]? = some 23773 ∧
    ordinaryCells[800]? = some 0x76b803fea03dfab6ef56b756c07da375daeb76b6efd68fd7575eb5dafabaf7d6800ebaeebbb5ff7fffdaeff77fffb6fb575d68fabfebd5ddbefb7aeef77bdf568ed7db6b5b31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23773 0x76b803fea03dfab6ef56b756c07da375daeb76b6efd68fd7575eb5dafabaf7d6800ebaeebbb5ff7fffdaeff77fffb6fb575d68fabfebd5ddbefb7aeef77bdf568ed7db6b5b31 = true := by decide +kernel

theorem closed : (searchMode 23773 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23773
