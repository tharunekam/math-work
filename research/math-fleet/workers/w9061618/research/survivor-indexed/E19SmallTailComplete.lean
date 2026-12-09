import E19SmallTailH3

namespace E19SmallTailComplete

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite : E19SmallTailH3.verified = true := by decide +kernel

theorem restores : ∀ rows, E19CensusOrder.Geometry rows → E19RegisteredFresh.Restorable rows :=
  E19SmallTailH3.restorable finite

theorem registered : E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 restores

end E19SmallTailComplete
#print axioms E19SmallTailComplete.finite
#print axioms E19SmallTailComplete.restores
#print axioms E19SmallTailComplete.registered
