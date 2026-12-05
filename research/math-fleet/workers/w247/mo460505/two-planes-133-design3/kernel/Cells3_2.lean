prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r22 : List (List Nat) := unpack 36 0xd1b3f0d1a730d194b0d18590d17550d16290d14250d13150d123b0d11390d10300c717c0c6f840c636e0c5b820c59730c57780c566d0c55670c54770c535f0c517e0c4f610c4c810c4b790c4a7b0c49750c467d0c45690c444e0c43620c416c0c3e830c3d7f0c3c6b0c3b5d
theorem ok22 : Good r22 m22 m23 36 := by
  constructor <;> decide +kernel
def r23 : List (List Nat) := unpack 36 0xd747d0d72820d6c810d6a6f0d65690d627a0d606e0d5e830d5a790d58700d56610d4e7b0d4c770d4a680d464f0d45640d446d0d42750d415c0d40710d3e5f0d3c670d3a490d38630d32430d313d0d2c5d0d2b4d0d2a360d28760d26350d242f0d1f230d1e220d1d2d0d1c6b
theorem ok23 : Good r23 m23 m24 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
