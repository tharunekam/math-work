prelude
import Masks10
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G10
def r74 : List (List Nat) := unpack 2 0x787f84767d82
theorem ok74 : Good r74 m74 m75 2 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G10
