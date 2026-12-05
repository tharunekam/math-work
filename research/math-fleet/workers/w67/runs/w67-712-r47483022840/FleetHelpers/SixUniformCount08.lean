import FleetHelpers.SixUniformSize
namespace FleetHelpers.SixUniformSize
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem count8 : checked 8=true := by decide +kernel
end FleetHelpers.SixUniformSize
