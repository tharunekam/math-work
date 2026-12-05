import FleetHelpers.CoreDegreeFrontier
import FleetHelpers.FourteenPilotData

namespace FleetHelpers.FourteenPilot.CoreFacts

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- The old bit mask has 174 registered triples. -/
theorem base_card : (present (triples oldVertices).length baseMask).length = 174 := by
  decide +kernel

theorem model_size : model.size = (pairs oldVertices).length := by decide +kernel
theorem model_budget : model.budget + required = model.size := by decide +kernel

end FleetHelpers.FourteenPilot.CoreFacts
