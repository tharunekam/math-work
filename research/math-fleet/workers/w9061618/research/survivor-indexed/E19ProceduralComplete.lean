import E19ProceduralH3

namespace E19ProceduralComplete

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem finite : E19ProceduralH3.verified = true := by decide +kernel

theorem restores : ∀ rows, E19CensusOrder.Geometry rows → E19RegisteredFresh.Restorable rows :=
  E19ProceduralH3.restorable finite

theorem registered : E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 restores

end E19ProceduralComplete
#print axioms E19ProceduralComplete.finite
#print axioms E19ProceduralComplete.restores
#print axioms E19ProceduralComplete.registered
