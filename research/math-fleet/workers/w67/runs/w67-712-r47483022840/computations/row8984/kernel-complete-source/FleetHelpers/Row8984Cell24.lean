import FleetHelpers.Row8984Rules

namespace FleetHelpers.Row8984.Cell24
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def ray0 : I → I → ℤ :=
  ![![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 1]]

def ray1 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 1]]

def ray2 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![1, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 1]]

theorem good2 : Good ray2 := good_cubic _ (by decide +kernel)

def ray3 : I → I → ℤ :=
  ![![1, 1, 1, 2, 0, 1], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![1, 1, 1, 1, 1, 1], ![0, 0, 1, 1, 0, 1]]

theorem good3 : Good ray3 := good_cubic _ (by decide +kernel)

theorem good1 : Good ray1 :=
  good_split ray1 ray2 ray3 1 4 (by decide) (by decide +kernel) (by decide +kernel) good2 good3

def ray4 : I → I → ℤ :=
  ![![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![1, 1, 1, 2, 0, 1], ![0, 0, 1, 1, 0, 1]]

def ray5 : I → I → ℤ :=
  ![![1, 1, 2, 1, 0, 1], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1], ![1, 1, 1, 2, 0, 1], ![0, 0, 1, 1, 0, 1]]

theorem good5 : Good ray5 := good_cubic _ (by decide +kernel)

def ray6 : I → I → ℤ :=
  ![![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 1, 0], ![1, 1, 2, 1, 0, 1], ![1, 1, 1, 2, 0, 1], ![0, 0, 1, 1, 0, 1]]

theorem good6 : Good ray6 := good_cubic _ (by decide +kernel)

theorem good4 : Good ray4 :=
  good_split ray4 ray5 ray6 0 3 (by decide) (by decide +kernel) (by decide +kernel) good5 good6

theorem good0 : Good ray0 :=
  good_split ray0 ray1 ray4 0 4 (by decide) (by decide +kernel) (by decide +kernel) good1 good4

end FleetHelpers.Row8984.Cell24
