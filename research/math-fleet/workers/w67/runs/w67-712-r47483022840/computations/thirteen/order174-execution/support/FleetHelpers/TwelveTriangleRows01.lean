import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source1 : List (List Nat × Nat) :=
  [([0,2,5],12),
    ([0,2,6],13),
    ([0,2,7],14),
    ([0,2,8],15),
    ([0,2,9],16),
    ([0,2,10],17),
    ([0,2,11],18),
    ([0,3,4],19),
    ([0,3,5],20),
    ([0,3,6],21),
    ([0,3,7],22),
    ([0,3,8],23)]

def rows1 : List (Nat × List Nat) :=
  [(12,[1,4,23]),
    (13,[1,5,24]),
    (14,[1,6,25]),
    (15,[1,7,26]),
    (16,[1,8,27]),
    (17,[1,9,28]),
    (18,[1,10,29]),
    (19,[2,3,30]),
    (20,[2,4,31]),
    (21,[2,5,32]),
    (22,[2,6,33]),
    (23,[2,7,34])]

theorem chunk1 : source1.map (row 12) = rows1 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
