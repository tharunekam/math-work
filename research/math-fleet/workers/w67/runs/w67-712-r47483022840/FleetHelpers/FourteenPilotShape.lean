import FleetHelpers.DegreeFrontier
import FleetHelpers.FourteenPilot

namespace FleetHelpers.FourteenPilot

open FleetHelpers.LinkCertificate FleetHelpers.LinkGeometry FleetHelpers.DegreeFrontier
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- The old bit mask has 174 registered triples. -/
theorem base_card : (present (triples oldVertices).length baseMask).length = 174 := by
  decide +kernel

private theorem model_size : model.size = (pairs oldVertices).length := by decide +kernel
private theorem model_budget : model.budget + required = model.size := by decide +kernel
private theorem old_clauses : model.clauses = triangleClauses oldVertices baseMask := by
  decide +kernel
private theorem vertex_cuts : cuts = minimumCuts oldVertices baseMask required := by
  decide +kernel

/-- This actual 13-vertex deletion representative cannot be extended to 221
triples on 14 vertices while satisfying the necessary maximum-deletion degrees. -/
theorem actual_case (m : Nat) (count : (present (pairs oldVertices).length m).length = required)
    (legal : Legal oldVertices baseMask m)
    (degrees : MeetsMinimum oldVertices baseMask required m) : False :=
  blocks model cuts oldVertices baseMask required model_size model_budget old_clauses rfl
    vertex_cuts reject m count legal degrees

#print axioms actual_case
end FleetHelpers.FourteenPilot
