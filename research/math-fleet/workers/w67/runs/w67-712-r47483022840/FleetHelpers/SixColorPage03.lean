import FleetHelpers.SixColorMasks

namespace FleetHelpers.SixColorMasks
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem page3 : testPage 3 = true := by decide +kernel
end FleetHelpers.SixColorMasks
