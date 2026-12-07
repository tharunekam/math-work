prelude
import FleetHelpers.MarkedRows.C334.Data

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row10 : rowValue family 10 = (true,7) := by decide +kernel
end
end FleetHelpers.MarkedRows.C334
