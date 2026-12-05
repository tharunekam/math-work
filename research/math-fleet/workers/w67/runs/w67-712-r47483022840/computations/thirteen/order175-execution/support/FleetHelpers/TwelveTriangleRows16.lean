import FleetHelpers.TriangleDictionary

namespace FleetHelpers.TriangleDictionary.Twelve

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def source16 : List (List Nat × Nat) :=
  [([5,7,10],192),
    ([5,7,11],193),
    ([5,8,9],194),
    ([5,8,10],195),
    ([5,8,11],196),
    ([5,9,10],197),
    ([5,9,11],198),
    ([5,10,11],199),
    ([6,7,8],200),
    ([6,7,9],201),
    ([6,7,10],202),
    ([6,7,11],203)]

def rows16 : List (Nat × List Nat) :=
  [(192,[46,49,58]),
    (193,[46,50,59]),
    (194,[47,48,60]),
    (195,[47,49,61]),
    (196,[47,50,62]),
    (197,[48,49,63]),
    (198,[48,50,64]),
    (199,[49,50,65]),
    (200,[51,52,56]),
    (201,[51,53,57]),
    (202,[51,54,58]),
    (203,[51,55,59])]

theorem chunk16 : source16.map (row 12) = rows16 := by decide +kernel

end FleetHelpers.TriangleDictionary.Twelve
