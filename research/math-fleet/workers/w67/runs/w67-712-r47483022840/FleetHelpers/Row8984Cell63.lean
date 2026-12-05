import FleetHelpers.Row8984Rules

namespace FleetHelpers.Row8984.Cell63
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ray0 : I → I → ℤ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 1]]

theorem good0 : Good ray0 := good_cubic _ (by decide +kernel)

end FleetHelpers.Row8984.Cell63
