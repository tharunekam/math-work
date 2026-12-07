prelude
import FleetHelpers.MarkedRows.C334.Data

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row13 : rowValue family 13 = (true,0) := by decide +kernel
end
end FleetHelpers.MarkedRows.C334
