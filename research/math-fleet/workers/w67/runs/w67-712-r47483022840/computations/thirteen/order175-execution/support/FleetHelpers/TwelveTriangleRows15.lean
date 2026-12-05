import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source15 : List (List Nat × Nat) :=
  [([4,8,10],180),
    ([4,8,11],181),
    ([4,9,10],182),
    ([4,9,11],183),
    ([4,10,11],184),
    ([5,6,7],185),
    ([5,6,8],186),
    ([5,6,9],187),
    ([5,6,10],188),
    ([5,6,11],189),
    ([5,7,8],190),
    ([5,7,9],191)]

def rows15 : List (Nat × List Nat) :=
  [(180,[41,43,61]),
    (181,[41,44,62]),
    (182,[42,43,63]),
    (183,[42,44,64]),
    (184,[43,44,65]),
    (185,[45,46,51]),
    (186,[45,47,52]),
    (187,[45,48,53]),
    (188,[45,49,54]),
    (189,[45,50,55]),
    (190,[46,47,56]),
    (191,[46,48,57])]

theorem chunk15 : source15.map (row 12) = rows15 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
