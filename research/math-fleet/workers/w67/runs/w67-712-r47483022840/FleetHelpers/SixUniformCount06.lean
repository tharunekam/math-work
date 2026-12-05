import FleetHelpers.SixUniformSize
namespace FleetHelpers.SixUniformSize
set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem count6 : checked 6=true := by decide +kernel
end FleetHelpers.SixUniformSize
