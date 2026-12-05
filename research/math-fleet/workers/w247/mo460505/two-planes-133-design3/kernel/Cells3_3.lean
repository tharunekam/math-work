prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r24 : List (List Nat) := unpack 36 0xe45500e436e0e425c0e40810e3f710e3e6d0e3d5f0e3b680e3a670e39490e38640e32600e31440e2c7c0e2b5e0e285b0e27760e25360e232f0e1d220e1c720e1b6c0e1a780e19740e18620e175a0e16350e15290e142a0e13260e124a0e113c0e10200e0f300d7c840d787e
theorem ok24 : Good r24 m24 m25 36 := by
  constructor <;> decide +kernel
def r25 : List (List Nat) := unpack 36 0xf35490f346f0f333f0f2e600f2d4f0f2a780f282c0f26310f21250f20240f1f2f0f1e2b0f1c750f1b4d0f1a5b0f19570f18270f161d0f15170f143d0f133b0f12320e737e0e6b820e696f0e5d840e597a0e58660e57700e56790e55610e4f630e4e830e4d7b0e4c7d0e4b77
theorem ok25 : Good r25 m25 m26 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
