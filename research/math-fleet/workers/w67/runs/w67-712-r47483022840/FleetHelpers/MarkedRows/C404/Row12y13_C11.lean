prelude
import FleetHelpers.MarkedRows.C404.Row12x13_Core

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row13_valid_11 : validColumn13 family 13 11 = true := by decide +kernel
end
end FleetHelpers.MarkedRows.C404
