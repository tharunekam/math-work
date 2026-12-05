prelude
import Masks8
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G8
def r70 : List (List Nat) := unpack 6 0x787b8076797e74777c73787c73777f72757a
theorem ok70 : Good r70 m70 m71 6 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G8
