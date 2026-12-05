import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source14 : List (List Nat × Nat) :=
  [([4,5,10],168),
    ([4,5,11],169),
    ([4,6,7],170),
    ([4,6,8],171),
    ([4,6,9],172),
    ([4,6,10],173),
    ([4,6,11],174),
    ([4,7,8],175),
    ([4,7,9],176),
    ([4,7,10],177),
    ([4,7,11],178),
    ([4,8,9],179)]

def rows14 : List (Nat × List Nat) :=
  [(168,[38,43,49]),
    (169,[38,44,50]),
    (170,[39,40,51]),
    (171,[39,41,52]),
    (172,[39,42,53]),
    (173,[39,43,54]),
    (174,[39,44,55]),
    (175,[40,41,56]),
    (176,[40,42,57]),
    (177,[40,43,58]),
    (178,[40,44,59]),
    (179,[41,42,60])]

theorem chunk14 : source14.map (row 12) = rows14 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
