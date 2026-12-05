prelude
import Masks8
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G8
def r58 : List (List Nat) := unpack 36 0x2e5f6c2e5b832e57822e566a2e55802e535d2e52812e51732e507e2e4a4e2e49702e47622e42662e417a2e3e462e3d5e2e3c752e3a402e39842e38772e37762e36782e353b2e30742e2f582d75782d74822d727f2d6e6f2d69712d68792d65672d606b2d5f7e2d5c832d5881
theorem ok58 : Good r58 m58 m59 36 := by
  constructor <;> decide +kernel
def r59 : List (List Nat) := unpack 36 0x30327630315a2f78792f76842f74812f6e7f2f6a7b2f67692f616d2f5e6b2f5b662f5a832f57732f565f2f54752f52822f4e5c2f4a642f497d2f47552f45652f447c2f415d2f40602f3d772f3c6c2f3a7a2f38802f364d2f35462f32592f31532e717f2e6d6f2e6b7d2e6779
theorem ok59 : Good r59 m59 m60 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G8
