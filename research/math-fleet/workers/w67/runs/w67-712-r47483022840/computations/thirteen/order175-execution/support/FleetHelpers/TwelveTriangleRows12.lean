import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source12 : List (List Nat × Nat) :=
  [([3,5,7],144),
    ([3,5,8],145),
    ([3,5,9],146),
    ([3,5,10],147),
    ([3,5,11],148),
    ([3,6,7],149),
    ([3,6,8],150),
    ([3,6,9],151),
    ([3,6,10],152),
    ([3,6,11],153),
    ([3,7,8],154),
    ([3,7,9],155)]

def rows12 : List (Nat × List Nat) :=
  [(144,[31,33,46]),
    (145,[31,34,47]),
    (146,[31,35,48]),
    (147,[31,36,49]),
    (148,[31,37,50]),
    (149,[32,33,51]),
    (150,[32,34,52]),
    (151,[32,35,53]),
    (152,[32,36,54]),
    (153,[32,37,55]),
    (154,[33,34,56]),
    (155,[33,35,57])]

theorem chunk12 : source12.map (row 12) = rows12 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
