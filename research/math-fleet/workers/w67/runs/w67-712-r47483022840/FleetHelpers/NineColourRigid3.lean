import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe3 : safeAt 3 = true := by decide +kernel
theorem count3 : sliceCount 3 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
