prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r26 : List (List Nat) := unpack 36 0xe28760e275c0e266e0e244f0e23640e226a0e206f0e1f4d0e1e350e1d440e1b5f0e19480e17380e151c0e135e0e113c0e0f800d76840d61640d60800d5c830d57780d4c500d4b630d46680d456b0d44740d42750d3f6c0d3e670d3d400d39730d36430d345d0d335e0d3247
theorem ok26 : Good r26 m26 m27 36 := by
  constructor <;> decide +kernel
def r27 : List (List Nat) := unpack 36 0xf203c0f1f370f1e810f1c5f0f1b600f1a6b0f18610f167f0f146f0f121d0e62630e607f0e5d7d0e5b840e4c610e4b500e47790e45680e43740e42830e41750e406c0e3f460e3e6b0e3d670e3b6d0e3a730e37690e36390e347e0e327a0e2f4e0e2e580e2d780e2c700e2b30
theorem ok27 : Good r27 m27 m28 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
