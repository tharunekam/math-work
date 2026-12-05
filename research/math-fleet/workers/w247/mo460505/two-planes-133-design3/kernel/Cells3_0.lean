prelude
import Masks3
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G3
def r18 : List (List Nat) := unpack 36 0xa3a830a395b0a38450a306a0a2f680a2e5c0a2d400a2b350a29330a28780a275a0a243e0a23720a21320a1c1e0a1b340a1a660a19620a187e0a176e0a16740a15700a12310a11250a10260a0f220a0e370a0d500a0c200a0b36097e8209788009747a097079096e81096a7c
theorem ok18 : Good r18 m18 m19 36 := by
  constructor <;> decide +kernel
def r19 : List (List Nat) := unpack 36 0xb1c630b1b550b1a6f0b193d0b18710b17490b16570b15530b14270b12230b11130b10390b0f370b0e2e0a6f7a0a6d820a677c0a616c0a59800a57710a546b0a53650a4f640a4d5f0a4a7f0a49770a48790a47730a46630a447b0a43690a424c0a41600a3f840a3c810a3b7d
theorem ok19 : Good r19 m19 m20 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G3
