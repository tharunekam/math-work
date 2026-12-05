import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe0 : safeAt 0 = true := by decide +kernel
theorem count0 : sliceCount 0 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
