import FleetHelpers.FourteenPilot
import FleetHelpers.FourteenPilotCoreCard
import FleetHelpers.FourteenPilotCoreClauses
import FleetHelpers.FourteenPilotCoreCuts

namespace FleetHelpers.FourteenPilot

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- The old bit mask has 174 registered triples. -/
theorem core_base_card : (present (triples oldVertices).length baseMask).length = 174 := CoreFacts.base_card

/-- This actual 13-vertex deletion representative cannot be extended to 221
triples on 14 vertices while satisfying the necessary maximum-deletion degrees. -/
theorem actual_core_case (m : Nat) (count : (present (pairs oldVertices).length m).length = required)
    (legal : Legal oldVertices baseMask m)
    (degrees : MeetsMinimum oldVertices baseMask required m) : False :=
  blocks model cuts oldVertices baseMask required CoreFacts.model_size CoreFacts.model_budget CoreFacts.old_clauses rfl
    CoreFacts.vertex_cuts reject m count legal degrees

#print axioms actual_core_case
end FleetHelpers.FourteenPilot
