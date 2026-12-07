prelude
import FleetHelpers.MarkedRows.C272.Data

namespace FleetHelpers.MarkedRows.C272
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row02 : rowValue family 2 = (true,43) := by decide +kernel
end
end FleetHelpers.MarkedRows.C272
