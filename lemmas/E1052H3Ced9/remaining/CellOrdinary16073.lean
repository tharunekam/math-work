import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16073
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[493]? = some 16073 ∧
    ordinaryCells[493]? = some 0x3b5c075d777d7debabedebad6003a0e3abaef5df747aedaebf7f6b7eba3afeebdff75effbeffafab6ddbdb47fdefbada37fdbd5ddbefb7aeef77bdf568ed7db6b5b2e := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16073 0x3b5c075d777d7debabedebad6003a0e3abaef5df747aedaebf7f6b7eba3afeebdff75effbeffafab6ddbdb47fdefbada37fdbd5ddbefb7aeef77bdf568ed7db6b5b2e = true := by decide +kernel

theorem closed : (searchMode 16073 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16073
