prelude
import Masks8
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G8
def r64 : List (List Nat) := unpack 36 0x3d4b533d485d3d465a3d457d3d426c3d41833d404a3d3f5f3c7d803c6e763c6d793c64663c636c3c61723c55703c505a3c4f673c4d6a3c494c3c465b3c43583c41543c3f823c3e5e3c3d473b6d763b656c3b636b3b62723b61773b4f5a3b4e6a3b4d733b4a4c3b49513b4458
theorem ok64 : Good r64 m64 m65 36 := by
  constructor <;> decide +kernel
def r65 : List (List Nat) := unpack 36 0x40414c3f686a3f676f3f66763f657b3f5b7f3f4e503f4d553f48803f475c3f46583f45633f446c3f436d3f424c3f41613e7f823e6f783e65683e63743e5b6a3e57723e4f523e4b4e3e455a3e416c3e3f4a3d70783d6f7b3d66683d656d3d64743d63793d50523d4f753d4c4e
theorem ok65 : Good r65 m65 m66 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G8
