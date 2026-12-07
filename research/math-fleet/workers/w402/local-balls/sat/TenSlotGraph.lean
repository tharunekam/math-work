import BallLabels
import OpenBall
import TriangleBall

namespace W402.BallLabels

/-- Neither shape of a rooted ten-slot ball supports the required interior
degrees while avoiding simple cycles of both lengths. -/
theorem no_ten_slot_model {triangle : Bool} (edge : Nat → Nat → Bool)
    (table : Table triangle edge) : False := by
  cases triangle with
  | false => exact W402.BallOpen.no_model (readValue edge) table.to_model
  | true => exact W402.BallTriangle.no_model (readValue edge) table.to_model

end W402.BallLabels
#print axioms W402.BallLabels.no_ten_slot_model
