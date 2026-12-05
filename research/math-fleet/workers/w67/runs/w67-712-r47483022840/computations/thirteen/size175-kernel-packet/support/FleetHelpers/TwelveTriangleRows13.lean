import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source13 : List (List Nat × Nat) :=
  [([3,7,10],156),
    ([3,7,11],157),
    ([3,8,9],158),
    ([3,8,10],159),
    ([3,8,11],160),
    ([3,9,10],161),
    ([3,9,11],162),
    ([3,10,11],163),
    ([4,5,6],164),
    ([4,5,7],165),
    ([4,5,8],166),
    ([4,5,9],167)]

def rows13 : List (Nat × List Nat) :=
  [(156,[33,36,58]),
    (157,[33,37,59]),
    (158,[34,35,60]),
    (159,[34,36,61]),
    (160,[34,37,62]),
    (161,[35,36,63]),
    (162,[35,37,64]),
    (163,[36,37,65]),
    (164,[38,39,45]),
    (165,[38,40,46]),
    (166,[38,41,47]),
    (167,[38,42,48])]

theorem chunk13 : source13.map (row 12) = rows13 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
