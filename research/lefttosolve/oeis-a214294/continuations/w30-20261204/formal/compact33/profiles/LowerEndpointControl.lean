import LowerEndpoint

namespace CapDP.LowerEndpoint
private def tiny : Access := fromTable (CapDP.LowerBand.tableOfArray #[#[],#[],#[0,0,0,32],#[0,32,0,0],#[0,0,32,0],#[0,35,0,0]])

/- Same physical cells cannot be claimed twice unless exactly inherited. -/
theorem collision_control : rootExcluded tiny [0] 64 64 8=true := by decide
theorem inherited_control : rootExcluded tiny [3] 64 64 0=false := by decide
theorem reflected_clear_control : rootExcluded tiny [0] 96 96 0=false := by decide
theorem reflected_collision_control : rootExcluded tiny [0] 96 128 8=true := by decide
theorem offset_control_negative : rootExcluded tiny [0] 162 96 4=true := by decide
theorem offset_control_positive : rootExcluded tiny [0] 162 96 5=false := by decide
theorem empty_chart_floor_control : floor 0 4=5 := by decide
theorem class_negative_control : classCheck tiny ⟨64,64,64,64⟩ [0] 8=true := by decide
theorem class_positive_control : classCheck tiny ⟨64,64,64,64⟩ [3] 8=false := by decide

end CapDP.LowerEndpoint
