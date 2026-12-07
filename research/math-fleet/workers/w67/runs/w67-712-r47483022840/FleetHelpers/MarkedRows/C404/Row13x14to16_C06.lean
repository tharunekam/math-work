prelude
import FleetHelpers.MarkedRows.C404.Row12x13_Core

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row14_valid_6 : validColumn13 family 14 6 = true := by decide +kernel
theorem row15_valid_6 : validColumn13 family 15 6 = true := by decide +kernel
theorem row16_valid_6 : validColumn13 family 16 6 = true := by decide +kernel
end
end FleetHelpers.MarkedRows.C404
