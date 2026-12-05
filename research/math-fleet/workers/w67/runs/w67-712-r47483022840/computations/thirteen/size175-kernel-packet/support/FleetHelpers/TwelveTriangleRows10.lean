import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source10 : List (List Nat × Nat) :=
  [([2,5,11],120),
    ([2,6,7],121),
    ([2,6,8],122),
    ([2,6,9],123),
    ([2,6,10],124),
    ([2,6,11],125),
    ([2,7,8],126),
    ([2,7,9],127),
    ([2,7,10],128),
    ([2,7,11],129),
    ([2,8,9],130),
    ([2,8,10],131)]

def rows10 : List (Nat × List Nat) :=
  [(120,[23,29,50]),
    (121,[24,25,51]),
    (122,[24,26,52]),
    (123,[24,27,53]),
    (124,[24,28,54]),
    (125,[24,29,55]),
    (126,[25,26,56]),
    (127,[25,27,57]),
    (128,[25,28,58]),
    (129,[25,29,59]),
    (130,[26,27,60]),
    (131,[26,28,61])]

theorem chunk10 : source10.map (row 12) = rows10 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
