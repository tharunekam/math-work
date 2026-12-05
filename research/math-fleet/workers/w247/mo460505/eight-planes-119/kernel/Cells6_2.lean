prelude
import Masks6
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G6
def r52 : List (List Nat) := unpack 36 0x2d3d642d3c542d3b532d3a692d37792d35712d347f2d30812c79832c647f2c617d2c50512c4e6f2c496c2c47812c46602c45842c43482c3f7c2c3d632c3c7e2c3a572c39582c38822c365c2c35782c333e2c31622c2f4d2c2d802b7a832b64802b5f792b5b782b50572b4d6f
theorem ok52 : Good r52 m52 m53 36 := by
  constructor <;> decide +kernel
def r53 : List (List Nat) := unpack 36 0x2f3d552f3c6b2f397b2f37732f32692e7b832e65812e637f2e52532e4b6e2e49692e48622e47842e454a2e417e2e40822e3e802e3c592e3b5a2e3a6a2e385e2e377a2e36712e33642e31352e2f662d7c832d617b2d5d7a2d52592d48842d46492d456a2d40652d3f662d3e63
theorem ok53 : Good r53 m53 m54 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G6
