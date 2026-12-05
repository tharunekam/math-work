import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe2 : safeAt 2 = true := by decide +kernel
theorem count2 : sliceCount 2 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
