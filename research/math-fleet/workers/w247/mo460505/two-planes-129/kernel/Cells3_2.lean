prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r22 : List (List Nat) := unpack 36 0xd61670d607d0d5c750d58730d56640d52680d50650d4e800d4c630d4a6a0d48690d454f0d44660d415b0d40830d3e770d3c810d3a490d38550d345f0d33570d323f0d313b0d2c4b0d2b370d28760d202f0d1f240d1e220d1d2d0d1c790d1b510d186f0d173d0d12470d1139
theorem ok22 : Good r22 m22 m23 36 := by
  constructor <;> decide +kernel
def r23 : List (List Nat) := unpack 36 0xe44460e43660e3f840e3e7b0e3d770e3c830e3b810e3a690e39490e38630e37550e34740e33600e32820e31400e2c560e2b4c0e28420e27760e20240e1d220e1c670e1b620e18780e17700e124a0e11480e10230e0f300d82840d787c0d747e0d727f0d707b0d6d710d627a
theorem ok23 : Good r23 m23 m24 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
