prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r18 : List (List Nat) := unpack 36 0xa555a0a547a0a53790a4d600a4b610a485f0a47510a45660a44650a434f0a40420a3f620a3b800a3a770a39730a387f0a377d0a306f0a2f5c0a2e7e0a2d3c0a2b350a28520a274e0a243e0a23720a21320a1e290a1c330a1b2a0a1a820a19560a18680a17640a16810a1559
theorem ok18 : Good r18 m18 m19 36 := by
  constructor <;> decide +kernel
def r19 : List (List Nat) := unpack 36 0xb42640b3f590b3e810b3b750b3a7f0b325d0b31550b303d0b2f390b2a4f0b29490b28340b26740b24330b222d0b202c0b1f350b1d210b1c6b0b1b4b0b1a650b195f0b18570b17510b166d0b153c0b14270b12230b11130b0e2e0a6b780a63760a5e750a5d670a5b700a5771
theorem ok19 : Good r19 m19 m20 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
