prelude
import FleetHelpers.MarkedRows.C404.Data

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem row14_count : (rowValue family 14).2 = 0 := by decide +kernel
theorem row15_count : (rowValue family 15).2 = 0 := by decide +kernel
theorem row16_count : (rowValue family 16).2 = 0 := by decide +kernel
end
end FleetHelpers.MarkedRows.C404
