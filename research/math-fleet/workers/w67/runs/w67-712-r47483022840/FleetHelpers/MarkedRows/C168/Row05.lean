prelude
import FleetHelpers.MarkedRows.C168.Data

namespace FleetHelpers.MarkedRows.C168
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row05 : rowValue family 5 = (true,16) := by decide +kernel
end
end FleetHelpers.MarkedRows.C168
