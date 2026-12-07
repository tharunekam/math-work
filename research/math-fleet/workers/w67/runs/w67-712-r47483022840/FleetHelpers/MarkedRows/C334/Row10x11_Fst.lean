prelude
import FleetHelpers.MarkedRows.C334.Row07x08_Core

namespace FleetHelpers.MarkedRows.C334
open FleetHelpers.MarkedRows FleetHelpers.MarkedExamples
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
theorem rowValue_fst11 (H : Family) (i : Nat) :
  (rowValue H i).1 = (List.range H.order).all (validColumn08 H i) := rfl
end
end FleetHelpers.MarkedRows.C334
