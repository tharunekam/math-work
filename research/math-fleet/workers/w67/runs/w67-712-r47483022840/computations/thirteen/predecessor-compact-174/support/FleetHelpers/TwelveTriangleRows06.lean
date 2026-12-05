import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source6 : List (List Nat × Nat) :=
  [([1,4,5],72),
    ([1,4,6],73),
    ([1,4,7],74),
    ([1,4,8],75),
    ([1,4,9],76),
    ([1,4,10],77),
    ([1,4,11],78),
    ([1,5,6],79),
    ([1,5,7],80),
    ([1,5,8],81),
    ([1,5,9],82),
    ([1,5,10],83)]

def rows6 : List (Nat × List Nat) :=
  [(72,[13,14,38]),
    (73,[13,15,39]),
    (74,[13,16,40]),
    (75,[13,17,41]),
    (76,[13,18,42]),
    (77,[13,19,43]),
    (78,[13,20,44]),
    (79,[14,15,45]),
    (80,[14,16,46]),
    (81,[14,17,47]),
    (82,[14,18,48]),
    (83,[14,19,49])]

theorem chunk6 : source6.map (row 12) = rows6 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
