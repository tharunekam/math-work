prelude
import Masks5
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G5
def r40 : List (List Nat) := unpack 36 0x1b4c7b1b4a5b1b47491b46571b43451b426f1b40821b3e5c1b3c611b3a581b38531b35841b285f1b273b1b264b1b25371b242e1b23311b222c1b212f1b20511b1f411b1e2a1b1d331a7f831a777d1a69761a656b1a637b1a5d721a585c1a577c1a54621a536c1a4f7a1a4e67
theorem ok40 : Good r40 m40 m41 36 := by
  constructor <;> decide +kernel
def r41 : List (List Nat) := unpack 36 0x1c3d5c1c3c731c3b611c3a441c39581c387b1c37531c36841c35501c28621c27601c26541c254c1c232e1c212c1c20701c1f521c1d2a1b7a7f1b75791b72811b70781b6b711b686d1b667d1b63671b62741b60731b5d651b5a7e1b566e1b547c1b52771b506a1b4f831b4e80
theorem ok41 : Good r41 m41 m42 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G5
