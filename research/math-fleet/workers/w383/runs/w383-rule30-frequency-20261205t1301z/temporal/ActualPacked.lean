import FormalConjectures.Other.Rule30
import PackedOrbit

namespace Rule30Packed

/-- Read the exact registered Rule 30 orbit at any site and time. -/
theorem packed_state (t : Nat) (i : Int) : read (packed t) (i+(t:Int))=Rule30.state t i :=
  orbit_correct Rule30.state (fun _ => rfl) (fun _ _ => rfl) t i

theorem packed_center (t : Nat) : (packed t).testBit t=Rule30.centerColumn t := by
  have cell := packed_state t 0
  simpa [read,Rule30.centerColumn] using cell

end Rule30Packed

#print axioms Rule30Packed.packed_state
#print axioms Rule30Packed.packed_center
