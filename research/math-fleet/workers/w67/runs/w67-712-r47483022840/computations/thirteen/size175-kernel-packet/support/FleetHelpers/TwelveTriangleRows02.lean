import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source2 : List (List Nat × Nat) :=
  [([0,3,9],24),
    ([0,3,10],25),
    ([0,3,11],26),
    ([0,4,5],27),
    ([0,4,6],28),
    ([0,4,7],29),
    ([0,4,8],30),
    ([0,4,9],31),
    ([0,4,10],32),
    ([0,4,11],33),
    ([0,5,6],34),
    ([0,5,7],35)]

def rows2 : List (Nat × List Nat) :=
  [(24,[2,8,35]),
    (25,[2,9,36]),
    (26,[2,10,37]),
    (27,[3,4,38]),
    (28,[3,5,39]),
    (29,[3,6,40]),
    (30,[3,7,41]),
    (31,[3,8,42]),
    (32,[3,9,43]),
    (33,[3,10,44]),
    (34,[4,5,45]),
    (35,[4,6,46])]

theorem chunk2 : source2.map (row 12) = rows2 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
