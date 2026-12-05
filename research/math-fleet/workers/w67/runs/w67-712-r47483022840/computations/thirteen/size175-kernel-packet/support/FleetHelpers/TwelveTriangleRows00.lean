import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source0 : List (List Nat × Nat) :=
  [([0,1,2],0),
    ([0,1,3],1),
    ([0,1,4],2),
    ([0,1,5],3),
    ([0,1,6],4),
    ([0,1,7],5),
    ([0,1,8],6),
    ([0,1,9],7),
    ([0,1,10],8),
    ([0,1,11],9),
    ([0,2,3],10),
    ([0,2,4],11)]

def rows0 : List (Nat × List Nat) :=
  [(0,[0,1,11]),
    (1,[0,2,12]),
    (2,[0,3,13]),
    (3,[0,4,14]),
    (4,[0,5,15]),
    (5,[0,6,16]),
    (6,[0,7,17]),
    (7,[0,8,18]),
    (8,[0,9,19]),
    (9,[0,10,20]),
    (10,[1,2,21]),
    (11,[1,3,22])]

theorem chunk0 : source0.map (row 12) = rows0 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
