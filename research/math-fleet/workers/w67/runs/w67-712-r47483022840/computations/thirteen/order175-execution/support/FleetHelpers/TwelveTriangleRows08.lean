import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source8 : List (List Nat × Nat) :=
  [([1,8,11],96),
    ([1,9,10],97),
    ([1,9,11],98),
    ([1,10,11],99),
    ([2,3,4],100),
    ([2,3,5],101),
    ([2,3,6],102),
    ([2,3,7],103),
    ([2,3,8],104),
    ([2,3,9],105),
    ([2,3,10],106),
    ([2,3,11],107)]

def rows8 : List (Nat × List Nat) :=
  [(96,[17,20,62]),
    (97,[18,19,63]),
    (98,[18,20,64]),
    (99,[19,20,65]),
    (100,[21,22,30]),
    (101,[21,23,31]),
    (102,[21,24,32]),
    (103,[21,25,33]),
    (104,[21,26,34]),
    (105,[21,27,35]),
    (106,[21,28,36]),
    (107,[21,29,37])]

theorem chunk8 : source8.map (row 12) = rows8 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
