import FleetHelpers.Row8984BoundaryCore

namespace FleetHelpers.Row8984.Face5_09
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ray0 : I → I → ℤ :=
  ![![0, 1, 1, 0, 1, 0], ![1, 0, 1, 0, 1, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem ok0 : Plain ray0 := plain_leaf _ (by decide +kernel)

end FleetHelpers.Row8984.Face5_09
