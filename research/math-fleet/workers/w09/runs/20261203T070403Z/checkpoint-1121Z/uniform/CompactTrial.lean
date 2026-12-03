import RowCheck

namespace MO121687.FiniteGrid
open MO121687.GridDP

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem compact_381_2 : coreCheck r381 2 = true := by
  let W := recordGrid r381 2
  have row : Fast.rows r381.w W 0 = Array.replicate (r381.w+1) 0 := rfl
  iterate 34 first
    | exact coreCheck_of_last r381 2 (by decide) _ row (by decide +kernel)
    | have next := Fast.checkedStep r381.w W _ _ _ row rfl
      conv_rhs at next => reduce
      clear row
      rename' next => row

end MO121687.FiniteGrid
