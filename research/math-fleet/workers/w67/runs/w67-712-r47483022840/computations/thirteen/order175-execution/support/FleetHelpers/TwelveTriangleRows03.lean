import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source3 : List (List Nat × Nat) :=
  [([0,5,8],36),
    ([0,5,9],37),
    ([0,5,10],38),
    ([0,5,11],39),
    ([0,6,7],40),
    ([0,6,8],41),
    ([0,6,9],42),
    ([0,6,10],43),
    ([0,6,11],44),
    ([0,7,8],45),
    ([0,7,9],46),
    ([0,7,10],47)]

def rows3 : List (Nat × List Nat) :=
  [(36,[4,7,47]),
    (37,[4,8,48]),
    (38,[4,9,49]),
    (39,[4,10,50]),
    (40,[5,6,51]),
    (41,[5,7,52]),
    (42,[5,8,53]),
    (43,[5,9,54]),
    (44,[5,10,55]),
    (45,[6,7,56]),
    (46,[6,8,57]),
    (47,[6,9,58])]

theorem chunk3 : source3.map (row 12) = rows3 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
