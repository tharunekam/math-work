prelude
import FleetHelpers.MarkedRows.C171.Data

namespace FleetHelpers.MarkedRows.C171
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row04 : rowValue family 4 = (true,17) := by decide +kernel
end
end FleetHelpers.MarkedRows.C171
