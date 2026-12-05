import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source17 : List (List Nat × Nat) :=
  [([6,8,9],204),
    ([6,8,10],205),
    ([6,8,11],206),
    ([6,9,10],207),
    ([6,9,11],208),
    ([6,10,11],209),
    ([7,8,9],210),
    ([7,8,10],211),
    ([7,8,11],212),
    ([7,9,10],213),
    ([7,9,11],214),
    ([7,10,11],215)]

def rows17 : List (Nat × List Nat) :=
  [(204,[52,53,60]),
    (205,[52,54,61]),
    (206,[52,55,62]),
    (207,[53,54,63]),
    (208,[53,55,64]),
    (209,[54,55,65]),
    (210,[56,57,60]),
    (211,[56,58,61]),
    (212,[56,59,62]),
    (213,[57,58,63]),
    (214,[57,59,64]),
    (215,[58,59,65])]

theorem chunk17 : source17.map (row 12) = rows17 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
