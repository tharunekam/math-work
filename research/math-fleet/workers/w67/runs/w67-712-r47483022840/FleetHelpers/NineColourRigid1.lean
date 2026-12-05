import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe1 : safeAt 1 = true := by decide +kernel
theorem count1 : sliceCount 1 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
