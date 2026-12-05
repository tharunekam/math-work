import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe8 : safeAt 8 = true := by decide +kernel
theorem count8 : sliceCount 8 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
