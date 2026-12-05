prelude
import Masks10
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G10
def r76 : List (List Nat) := unpack 10 0x7a7d84787b8276798074777e72757c707f8470737a6e7d826e73846e7178
theorem ok76 : Good r76 m76 m77 10 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G10
