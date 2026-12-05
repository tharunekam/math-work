prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r42 : List (List Nat) := unpack 36 0x1d516b1d4c6e1d4a711d48531d47541d465e1d455d1d42691d407c1d3c781d3a431d39741d38841d36731d34771d32671d30411d2e6d1d2c7b1d26551d246f1d20491c69831c66811c5a5b1c546f1c526d1c4d711c47531c45511c44611c43621c414e1c3f651c38721c3650
theorem ok42 : Good r42 m42 m43 36 := by
  constructor <;> decide +kernel
def r43 : List (List Nat) := unpack 36 0x1f32431f306f1f2e7d1f28571f26711f224b1e6b831e68691e5c5d1e56711e536f1e49551e48701e46631e45641e43731e41671e39441e38521e37841e36741e33781e31421e2f6a1e2d6e1e2b7c1e294c1e273c1e254a1e23541e21401e1f721d6c831d686a1d5c631d5672
theorem ok43 : Good r43 m43 m44 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
