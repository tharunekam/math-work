import FleetHelpers.ThirteenDegreeBitmap
import FleetHelpers.FourteenPilotData

namespace FleetHelpers.FourteenPilot.CoreFacts

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem vertex_cuts : cuts = minimumCuts oldVertices baseMask required := by
  change cuts = minimumCuts 13 baseMask required
  rw [FleetHelpers.DegreeBitmap.Thirteen.minimumCuts_eq]
  decide +kernel

end FleetHelpers.FourteenPilot.CoreFacts
