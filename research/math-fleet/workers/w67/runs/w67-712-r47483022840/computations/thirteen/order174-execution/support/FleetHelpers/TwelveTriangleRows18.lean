import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source18 : List (List Nat × Nat) :=
  [([8,9,10],216),
    ([8,9,11],217),
    ([8,10,11],218),
    ([9,10,11],219)]

def rows18 : List (Nat × List Nat) :=
  [(216,[60,61,63]),
    (217,[60,62,64]),
    (218,[61,62,65]),
    (219,[63,64,65])]

theorem chunk18 : source18.map (row 12) = rows18 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
