prelude
import Masks2
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G2
def r22 : List (List Nat) := unpack 36 0xb145d0b127b0b10230b0e330a60650a5c7b0a59790a57840a4d7f0a4b700a485f0a475e0a44750a41640a406f0a3e830a3d710a3c820a3b420a3a810a39630a38690a363f0a34350a334c0a315b0a307a0a2d430a2b4a0a2a540a29740a286c0a272c0a24720a23580a2137
theorem ok22 : Good r22 m22 m23 36 := by
  constructor <;> decide +kernel
def r23 : List (List Nat) := unpack 36 0xb55760b4e720b4a600b49670b44660b43690b41710b40730b3d6a0b3c650b3b3e0b3a6c0b384d0b347d0b325b0b315c0b30450b2f460b2e4c0b2d6d0b2b750b296e0b26590b253f0b246b0b22620b215f0b20350b1f360b1e4b0b1d2a0b1c420b1b370b1a390b18770b1681
theorem ok23 : Good r23 m23 m24 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G2
