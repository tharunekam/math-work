prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r24 : List (List Nat) := unpack 36 0xf3a570f36610f35590f34410f333d0f2e4d0f2d390f2a780f282c0f26310f242f0f21250f20230f1e2b0f1c5f0f1b560f18270f161d0f15170f14490f133b0f12320e717f0e6f7c0e617a0e5f7e0e5b750e587d0e57730e52790e51680e4f650e4e6e0e4d800e4b640e476a
theorem ok24 : Good r24 m24 m25 36 := by
  constructor <;> decide +kernel
def r25 : List (List Nat) := unpack 36 0x102978102531101f2f101d2c101c6d101b5f10182b10172710162810151e10144c10134a1012221011320f76800f74810f6f730f6c840f6a7b0f63690f627f0f5e770f5c600f5b6d0f5a750f58660f556e0f547c0f50820f4e650f4c520f4a510f435d0f42830f3e6b0f3c4b
theorem ok25 : Good r25 m25 m26 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
