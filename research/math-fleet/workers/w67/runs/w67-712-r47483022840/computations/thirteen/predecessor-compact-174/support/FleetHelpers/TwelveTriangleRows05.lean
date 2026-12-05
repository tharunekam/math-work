import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source5 : List (List Nat × Nat) :=
  [([1,2,8],60),
    ([1,2,9],61),
    ([1,2,10],62),
    ([1,2,11],63),
    ([1,3,4],64),
    ([1,3,5],65),
    ([1,3,6],66),
    ([1,3,7],67),
    ([1,3,8],68),
    ([1,3,9],69),
    ([1,3,10],70),
    ([1,3,11],71)]

def rows5 : List (Nat × List Nat) :=
  [(60,[11,17,26]),
    (61,[11,18,27]),
    (62,[11,19,28]),
    (63,[11,20,29]),
    (64,[12,13,30]),
    (65,[12,14,31]),
    (66,[12,15,32]),
    (67,[12,16,33]),
    (68,[12,17,34]),
    (69,[12,18,35]),
    (70,[12,19,36]),
    (71,[12,20,37])]

theorem chunk5 : source5.map (row 12) = rows5 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
