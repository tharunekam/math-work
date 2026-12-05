prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r24 : List (List Nat) := unpack 36 0xc3e6a0c3d440c3c690c3b650c3a6b0c38410c35810c335d0c327c0c30780c2d4c0c2c560c2b760c2a6e0c292e0c26740c255a0c23390c225f0c21680c20820c1e6d0c1d4b0c1c370c1b4e0c19240c17460c15360c13340c115c0c0f6c0c0d7e0b74840b61680b5e7e0b5a83
theorem ok24 : Good r24 m24 m25 36 := by
  constructor <;> decide +kernel
def r25 : List (List Nat) := unpack 36 0xd31480d304e0d2f6f0d2d770d2b700d285b0d27410d263b0d253c0d24620d234f0d22370d21380d204d0d1f2c0d1e3a0d1d350d1c7f0d1a790d18690d165f0d147d0d126d0d101b0c62670c5e7d0c5b7b0c59840c4d720c4a610c49600c45770c43660c42710c40830c3f73
theorem ok25 : Good r25 m25 m26 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
