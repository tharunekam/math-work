import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source7 : List (List Nat × Nat) :=
  [([1,5,11],84),
    ([1,6,7],85),
    ([1,6,8],86),
    ([1,6,9],87),
    ([1,6,10],88),
    ([1,6,11],89),
    ([1,7,8],90),
    ([1,7,9],91),
    ([1,7,10],92),
    ([1,7,11],93),
    ([1,8,9],94),
    ([1,8,10],95)]

def rows7 : List (Nat × List Nat) :=
  [(84,[14,20,50]),
    (85,[15,16,51]),
    (86,[15,17,52]),
    (87,[15,18,53]),
    (88,[15,19,54]),
    (89,[15,20,55]),
    (90,[16,17,56]),
    (91,[16,18,57]),
    (92,[16,19,58]),
    (93,[16,20,59]),
    (94,[17,18,60]),
    (95,[17,19,61])]

theorem chunk7 : source7.map (row 12) = rows7 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
