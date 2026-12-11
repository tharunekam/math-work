import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary21937
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[731]? = some 21937 ∧
    ordinaryCells[731]? = some 0xdc000075deefbe009eb1eb5feaffb56efbed47fd5f568003758fba0efbefa8fbeafb6b750676003bb6b5b757fdab75ff576d000077ac77afab7d6f4ed6dbbb7df57fdff7fd5063aefbefbefbed77fbfeaebdb5d46eaeedef5ddeef7bead1d7db6b5b33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 21937 0xdc000075deefbe009eb1eb5feaffb56efbed47fd5f568003758fba0efbefa8fbeafb6b750676003bb6b5b757fdab75ff576d000077ac77afab7d6f4ed6dbbb7df57fdff7fd5063aefbefbefbed77fbfeaebdb5d46eaeedef5ddeef7bead1d7db6b5b33 = true := by decide +kernel

theorem closed : (searchMode 21937 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary21937
