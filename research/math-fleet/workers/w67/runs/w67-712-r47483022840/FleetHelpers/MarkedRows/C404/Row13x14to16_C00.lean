prelude
import FleetHelpers.MarkedRows.C404.Row12x13_Core

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row14_valid_0 : validColumn13 family 14 0 = true := by decide +kernel
theorem row15_valid_0 : validColumn13 family 15 0 = true := by decide +kernel
theorem row16_valid_0 : validColumn13 family 16 0 = true := by decide +kernel
end
end FleetHelpers.MarkedRows.C404
