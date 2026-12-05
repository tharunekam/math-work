import FleetHelpers.Row8984BoundaryCore

namespace FleetHelpers.Row8984.Face4_03
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ray0 : I → I → ℤ :=
  ![![0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

def ray1 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

def ray2 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![1, 1, 2, 1, 0, 1], ![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem ok2 : Plain ray2 := plain_leaf _ (by decide +kernel)

def ray3 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0], ![1, 1, 2, 1, 0, 1], ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem ok3 : Plain ray3 := plain_leaf _ (by decide +kernel)

theorem ok1 : Plain ray1 :=
  plain_split ray1 ray2 ray3 1 3 (by decide) (by decide +kernel) (by decide +kernel) ok2 ok3

def ray4 : I → I → ℤ :=
  ![![0, 1, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0], ![1, 1, 1, 2, 0, 1], ![1, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem ok4 : Plain ray4 := plain_leaf _ (by decide +kernel)

theorem ok0 : Plain ray0 :=
  plain_split ray0 ray1 ray4 0 3 (by decide) (by decide +kernel) (by decide +kernel) ok1 ok4

end FleetHelpers.Row8984.Face4_03
