import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source4 : List (List Nat × Nat) :=
  [([0,7,11],48),
    ([0,8,9],49),
    ([0,8,10],50),
    ([0,8,11],51),
    ([0,9,10],52),
    ([0,9,11],53),
    ([0,10,11],54),
    ([1,2,3],55),
    ([1,2,4],56),
    ([1,2,5],57),
    ([1,2,6],58),
    ([1,2,7],59)]

def rows4 : List (Nat × List Nat) :=
  [(48,[6,10,59]),
    (49,[7,8,60]),
    (50,[7,9,61]),
    (51,[7,10,62]),
    (52,[8,9,63]),
    (53,[8,10,64]),
    (54,[9,10,65]),
    (55,[11,12,21]),
    (56,[11,13,22]),
    (57,[11,14,23]),
    (58,[11,15,24]),
    (59,[11,16,25])]

theorem chunk4 : source4.map (row 12) = rows4 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
