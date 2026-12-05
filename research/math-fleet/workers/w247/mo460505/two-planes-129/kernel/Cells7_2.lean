prelude
import Masks7
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
noncomputable section
namespace MO460505.Ambient.G7
def r54 : List (List Nat) := unpack 36 0x2e39662e383c2e37802e36742e35642e34562e33542e30602e2f4c2d7e7f2d747a2d6e772d6c712d6a6f2d67692d64792d60842d5e812d5b6b2d596d2d58652d56762d54752d52782d50722d4d572d4c832d495d2d46552d445f2d42822d40702d3e732d3b7d2d3a662d3880
theorem ok54 : Good r54 m54 m55 36 := by
  constructor <;> decide +kernel
def r55 : List (List Nat) := unpack 36 0x2f4b5f2f46612f44842f41712f407c2f3d7f2f3a822f38742f36572f35482f324d2f31452e7d7f2e6d772e6b712e696f2e637a2e5d812e57652e53762e525a2e51782e505c2e4f722e4b842e46752e45552e44832e435f2e424a2e41822e40682e3f702e3e792e3d732e3a4e
theorem ok55 : Good r55 m55 m56 36 := by
  constructor <;> decide +kernel
end MO460505.Ambient.G7
