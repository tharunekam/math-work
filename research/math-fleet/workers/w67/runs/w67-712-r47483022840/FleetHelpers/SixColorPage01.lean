import FleetHelpers.SixColorMasks

namespace FleetHelpers.SixColorMasks
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem page1 : testPage 1 = true := by decide +kernel
end FleetHelpers.SixColorMasks
