prelude
import FleetHelpers.MarkedRows.C404.Data

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row11 : rowValue family 11 = (true,10) := by decide +kernel
end
end FleetHelpers.MarkedRows.C404
