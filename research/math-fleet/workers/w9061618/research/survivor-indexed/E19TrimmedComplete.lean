import E19TrimmedH3

namespace E19TrimmedComplete

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite : E19TrimmedH3.verified = true := by decide +kernel

theorem restores : ∀ rows, E19CensusOrder.Geometry rows → E19RegisteredFresh.Restorable rows :=
  E19TrimmedH3.restorable finite

theorem registered : E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 restores

end E19TrimmedComplete
#print axioms E19TrimmedComplete.finite
#print axioms E19TrimmedComplete.restores
#print axioms E19TrimmedComplete.registered
