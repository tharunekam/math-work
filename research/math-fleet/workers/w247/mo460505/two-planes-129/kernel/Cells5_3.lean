prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r40 : List (List Nat) := unpack 36 0x1f396d1f38611f34591f334b1f32671f31411f28551f27491f265f1f25371f23301f224f1f213d1e77811e6d6f1e657c1e5d801e5c641e5b821e577a1e53841e507f1e4f5f1e4d741e4b721e4a791e49591e48831e477d1e42461e41701e407b1e3f751e3c731e3b691e3a71
theorem ok40 : Good r40 m40 m41 36 := by
  constructor <;> decide +kernel
def r41 : List (List Nat) := unpack 36 0x20376120345c20335a203278203168202b3620286c2027562026622025602022522021501f7a831f787e1f6c801f6a731f687d1f65791f62821f60811f5e841f5c7c1f5a7b1f58631f567f1f52761f50751f4d691f4c5b1f4a6b1f45571f42771f40641f3e511f3c741f3a54
theorem ok41 : Good r41 m41 m42 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
