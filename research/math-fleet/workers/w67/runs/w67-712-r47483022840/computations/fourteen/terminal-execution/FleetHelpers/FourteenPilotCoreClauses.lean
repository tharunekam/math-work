import FleetHelpers.CoreDegreeFrontier
import FleetHelpers.FourteenPilotData

namespace FleetHelpers.FourteenPilot.CoreFacts

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem old_clauses : model.clauses = triangleClauses oldVertices baseMask := by
  decide +kernel

end FleetHelpers.FourteenPilot.CoreFacts
