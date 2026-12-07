prelude
import FleetHelpers.MarkedRows.C404.Data

namespace FleetHelpers.MarkedRows.C404
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

def validColumn13 (H : Family) (i j : Nat) : Bool :=
  link H i j < 2^H.order && link H i j == link H j i &&
    (!H.destinations.testBit i || !H.destinations.testBit j || !edge H H.centre i j) &&
    (List.range H.order).all (fun k => edge H i j k == edge H i k j &&
      (!edge H i j k || (i != j && j != k && i != k &&
        (link H i j &&& link H i k &&& link H j k) == 0)))

theorem rowValue_fst13 (H : Family) (i : Nat) :
    (rowValue H i).1 = (List.range H.order).all (validColumn13 H i) := rfl
end
end FleetHelpers.MarkedRows.C404
