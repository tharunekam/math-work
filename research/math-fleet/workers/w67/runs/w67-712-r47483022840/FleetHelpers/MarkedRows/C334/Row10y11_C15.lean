prelude
import FleetHelpers.MarkedRows.C334.Row07x08_Core

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row11_valid_15 : validColumn08 family 11 15 = true := by decide +kernel
end
end FleetHelpers.MarkedRows.C334
