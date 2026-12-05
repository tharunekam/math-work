import FleetHelpers.NineColourRigid
namespace FleetHelpers.NineColourRigid
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem safe6 : safeAt 6 = true := by decide +kernel
theorem count6 : sliceCount 6 = 45 := by decide +kernel
end FleetHelpers.NineColourRigid
