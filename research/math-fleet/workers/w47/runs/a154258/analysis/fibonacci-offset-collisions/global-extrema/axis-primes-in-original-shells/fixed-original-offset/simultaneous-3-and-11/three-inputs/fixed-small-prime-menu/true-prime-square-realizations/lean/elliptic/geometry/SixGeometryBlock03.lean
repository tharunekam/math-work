import SixGeometryData

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixGeometry
theorem geometry_block_3 : RowBlock 3 ∧ AxisBlock 3 := by decide +kernel
#print axioms geometry_block_3
end A154258.SixGeometry
