import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source11 : List (List Nat × Nat) :=
  [([2,8,11],132),
    ([2,9,10],133),
    ([2,9,11],134),
    ([2,10,11],135),
    ([3,4,5],136),
    ([3,4,6],137),
    ([3,4,7],138),
    ([3,4,8],139),
    ([3,4,9],140),
    ([3,4,10],141),
    ([3,4,11],142),
    ([3,5,6],143)]

def rows11 : List (Nat × List Nat) :=
  [(132,[26,29,62]),
    (133,[27,28,63]),
    (134,[27,29,64]),
    (135,[28,29,65]),
    (136,[30,31,38]),
    (137,[30,32,39]),
    (138,[30,33,40]),
    (139,[30,34,41]),
    (140,[30,35,42]),
    (141,[30,36,43]),
    (142,[30,37,44]),
    (143,[31,32,45])]

theorem chunk11 : source11.map (row 12) = rows11 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
