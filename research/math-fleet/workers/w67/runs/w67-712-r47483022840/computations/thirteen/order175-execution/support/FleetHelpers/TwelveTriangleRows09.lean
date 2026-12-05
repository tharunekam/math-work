import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source9 : List (List Nat × Nat) :=
  [([2,4,5],108),
    ([2,4,6],109),
    ([2,4,7],110),
    ([2,4,8],111),
    ([2,4,9],112),
    ([2,4,10],113),
    ([2,4,11],114),
    ([2,5,6],115),
    ([2,5,7],116),
    ([2,5,8],117),
    ([2,5,9],118),
    ([2,5,10],119)]

def rows9 : List (Nat × List Nat) :=
  [(108,[22,23,38]),
    (109,[22,24,39]),
    (110,[22,25,40]),
    (111,[22,26,41]),
    (112,[22,27,42]),
    (113,[22,28,43]),
    (114,[22,29,44]),
    (115,[23,24,45]),
    (116,[23,25,46]),
    (117,[23,26,47]),
    (118,[23,27,48]),
    (119,[23,28,49])]

theorem chunk9 : source9.map (row 12) = rows9 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
